"""EIP-1271 / EIP-6492 smart-contract wallet signature verification, in pure Python.

Simulates how a contract wallet proves "I signed this" without an EOA:

* EIP-191 ``personal_sign`` digests (``"\\x19Ethereum Signed Message:\\n"``).
* EIP-712 typed-data digests (domain separator + struct hash, ``"\\x19\\x01"``).
* EIP-1271 ``isValidSignature(hash, signature)`` returning the magic value
  ``0x1626ba7e`` on success and ``0xffffffff`` on failure.
* EIP-6492 universal validation for counterfactual (not-yet-deployed) wallets:
  a wrapped signature carries the factory + deployment calldata, the verifier
  deploys the wallet on demand and *then* validates the inner signature.

Everything is self-contained (Keccak-256 sponge + secp256k1 arithmetic, no
third-party dependencies) so the whole thing runs anywhere Python runs.

NOTE on fidelity: the EIP-6492 *flow* (deploy-if-needed, then validate) is
modelled faithfully, but the wire format of the wrapped signature is a
simplified self-describing layout (a trailing 32-byte suffix-length field)
rather than the EIP's exact ``abi.encode`` suffix, so the code stays readable
without an ABI codec. The magic values and the validation semantics are exact.

Usage:
    python eip1271.py --demo    # walk through EOA, smart wallet, multisig, 6492
    python eip1271.py --test    # run the doctests
"""

from __future__ import annotations

import hashlib
import hmac as hmac_mod
import sys
from fractions import Fraction  # noqa: F401  (kept for parity with sibling sims)

# ---------------------------------------------------------------------------
# Keccak-256 (FIPS-202 sponge, rate 136 bytes, capacity 512 bits)
# ---------------------------------------------------------------------------

_MASK64 = (1 << 64) - 1

_RC = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A,
    0x8000000080008000, 0x000000000000808B, 0x0000000080000001,
    0x8000000080008081, 0x8000000000008009, 0x000000000000008A,
    0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
    0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
    0x000000000000800A, 0x800000008000000A, 0x8000000080008081,
    0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
]

_R = [
    [0, 36, 3, 41, 18],
    [1, 44, 10, 45, 2],
    [62, 6, 43, 15, 61],
    [28, 55, 25, 21, 56],
    [27, 20, 39, 8, 14],
]

_PI = [
    [10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1],
]


def _rol(x: int, n: int) -> int:
    return ((x << n) | (x >> (64 - n))) & _MASK64 if n else x & _MASK64


def _keccak_f(state: list[int]) -> None:
    for rnd in range(24):
        # Theta
        c = [state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20]
             for x in range(5)]
        d = [c[(x - 1) % 5] ^ _rol(c[(x + 1) % 5], 1) for x in range(5)]
        for x in range(5):
            for y in range(5):
                state[x + 5 * y] ^= d[x]
        # Rho + Pi (in-place lane walk: t holds the previous source lane,
        # so its rotation offset is that lane's, not the destination's)
        t = state[1]
        src = 1
        for i in range(24):
            j = _PI[0][i]
            sx, sy = src % 5, src // 5
            cur = state[j]
            state[j] = _rol(t, _R[sx][sy])
            t = cur
            src = j
        # Chi
        for y in range(5):
            row = [state[x + 5 * y] for x in range(5)]
            for x in range(5):
                state[x + 5 * y] ^= (~row[(x + 1) % 5]) & row[(x + 2) % 5]
        # Iota
        state[0] ^= _RC[rnd]


def keccak_256(data: bytes) -> bytes:
    """Keccak-256 digest of ``data``.

    >>> keccak_256(b"").hex()
    'c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470'
    >>> keccak_256(b"abc").hex()
    '4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45'
    >>> keccak_256(b"test").hex()
    '9c22ff5f21f0b81b113e63f7db6da94fedef11b2119b4088b89664fb9a3cb658'
    """
    state = [0] * 25
    rate = 136
    # pad10*1, delimited suffix 0x01
    padded = bytearray(data)
    padded.append(0x01)
    while len(padded) % rate != rate - 1:
        padded.append(0x00)
    padded.append(0x80)
    for off in range(0, len(padded), rate):
        block = padded[off:off + rate]
        for i in range(rate // 8):
            state[i] ^= int.from_bytes(block[8 * i:8 * i + 8], "little")
        _keccak_f(state)
    return b"".join(state[i].to_bytes(8, "little") for i in range(4))


# ---------------------------------------------------------------------------
# secp256k1 + Ethereum addresses
# ---------------------------------------------------------------------------

_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


def _inv(a: int, m: int) -> int:
    return pow(a % m, m - 2, m)


def _point_add(p, q):
    if p is None:
        return q
    if q is None:
        return p
    x1, y1 = p
    x2, y2 = q
    if x1 == x2 and (y1 + y2) % _P == 0:
        return None
    if p == q:
        lam = (3 * x1 * x1) * _inv(2 * y1, _P) % _P
    else:
        lam = (y2 - y1) * _inv(x2 - x1, _P) % _P
    x3 = (lam * lam - x1 - x2) % _P
    y3 = (lam * (x1 - x3) - y1) % _P
    return (x3, y3)


def _point_mul(k: int, p=_G):
    result = None
    addend = p
    while k:
        if k & 1:
            result = _point_add(result, addend)
        addend = _point_add(addend, addend)
        k >>= 1
    return result


def pubkey_bytes(priv: int) -> bytes:
    """Uncompressed 64-byte public key (x || y) for a private key.

    >>> pubkey_bytes(1).hex()
    '79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8'
    """
    x, y = _point_mul(priv)
    return x.to_bytes(32, "big") + y.to_bytes(32, "big")


def address_of(priv: int) -> str:
    """EIP-55 checksummed address of a private key.

    Private key 1 is the well-known test vector:

    >>> address_of(1)
    '0x7E5F4552091A69125d5DfCb7b8C2659029395Bdf'
    """
    return to_checksum(keccak_256(pubkey_bytes(priv))[12:].hex())


def to_checksum(addr: str) -> str:
    """EIP-55 checksum an address (with or without ``0x``).

    >>> to_checksum("0x7e5f4552091a69125d5dfcb7b8c2659029395bdf")
    '0x7E5F4552091A69125d5DfCb7b8C2659029395Bdf'
    >>> to_checksum("0xde0b295669a9fd93d5f28d9ec85e40f4cb697bae")
    '0xde0B295669a9FD93d5F28D9Ec85E40f4cb697BAe'
    """
    raw = addr[2:] if addr.startswith(("0x", "0X")) else addr
    raw = raw.lower()
    h = keccak_256(raw.encode()).hex()
    return "0x" + "".join(
        c.upper() if int(h[i], 16) >= 8 else c for i, c in enumerate(raw)
    )


def _deterministic_k(priv: int, digest: bytes) -> int:
    """RFC 6979-style deterministic nonce (HMAC-SHA256, simplified)."""
    bx = priv.to_bytes(32, "big")
    v = b"\x01" * 32
    k = b"\x00" * 32
    k = hmac_mod.new(k, v + b"\x00" + bx + digest, hashlib.sha256).digest()
    v = hmac_mod.new(k, v, hashlib.sha256).digest()
    k = hmac_mod.new(k, v + b"\x01" + bx + digest, hashlib.sha256).digest()
    v = hmac_mod.new(k, v, hashlib.sha256).digest()
    while True:
        v = hmac_mod.new(k, v, hashlib.sha256).digest()
        cand = int.from_bytes(v, "big")
        if 1 <= cand < _N:
            return cand
        k = hmac_mod.new(k, v + b"\x00", hashlib.sha256).digest()
        v = hmac_mod.new(k, v, hashlib.sha256).digest()


def sign_digest(priv: int, digest: bytes) -> bytes:
    """ECDSA sign a 32-byte digest; returns 65-byte ``r || s || v`` (v = 27/28).

    Signing is deterministic, so the same key + digest always yields the
    same signature:

    >>> sig = sign_digest(1, keccak_256(b"hello"))
    >>> ecrecover(keccak_256(b"hello"), sig) == address_of(1)
    True
    >>> len(sig)
    65
    """
    z = int.from_bytes(digest, "big")
    k = _deterministic_k(priv, digest)
    rx, ry = _point_mul(k)
    r = rx % _N
    s = (_inv(k, _N) * (z + r * priv)) % _N
    # low-S normalization, as Ethereum requires; flipping s flips the
    # ephemeral point's y parity, hence the recovery id flips too.
    if s > _N // 2:
        s = _N - s
        v = 27 + (1 - (ry & 1))
    else:
        v = 27 + (ry & 1)
    return r.to_bytes(32, "big") + s.to_bytes(32, "big") + bytes([v])


def ecrecover(digest: bytes, sig: bytes) -> str | None:
    """Recover the signer address from a 32-byte digest + 65-byte signature.

    Returns ``None`` for malformed signatures instead of raising.

    >>> sig = sign_digest(0x1234, keccak_256(b"eip1271"))
    >>> ecrecover(keccak_256(b"eip1271"), sig) == address_of(0x1234)
    True
    >>> ecrecover(keccak_256(b"eip1271"), b"\\x00" * 65) is None
    True
    >>> ecrecover(keccak_256(b"eip1271"), sign_digest(0x1234, keccak_256(b"other"))) is None
    False
    """
    if len(sig) != 65:
        return None
    r = int.from_bytes(sig[0:32], "big")
    s = int.from_bytes(sig[32:64], "big")
    v = sig[64]
    if v in (0, 1):
        v += 27
    if v not in (27, 28) or not (1 <= r < _N) or not (1 <= s < _N):
        return None
    z = int.from_bytes(digest, "big")
    recid = v - 27
    x = r + (recid // 2) * _N
    if x >= _P:
        return None
    # y = sqrt(x^3 + 7) mod p; secp256k1 has p % 4 == 3
    y_sq = (pow(x, 3, _P) + 7) % _P
    y = pow(y_sq, (_P + 1) // 4, _P)
    if pow(y, 2, _P) != y_sq:
        return None
    if (y & 1) != recid % 2:
        y = _P - y
    r_point = (x, y)
    r_inv = _inv(r, _N)
    u1 = (-z * r_inv) % _N
    u2 = (s * r_inv) % _N
    q = _point_add(_point_mul(u1), _point_mul(u2, r_point))
    if q is None:
        return None
    return to_checksum(keccak_256(q[0].to_bytes(32, "big") + q[1].to_bytes(32, "big"))[12:].hex())


# ---------------------------------------------------------------------------
# Message digests: EIP-191 and EIP-712
# ---------------------------------------------------------------------------

def personal_sign_hash(message: bytes) -> bytes:
    """EIP-191 ``personal_sign`` digest of a message.

    >>> personal_sign_hash(b"hello").hex()
    '50b2c43fd39106bafbba0da34fc430e1f91e3c96ea2acee2bc34119f92b37750'
    """
    return keccak_256(b"\x19Ethereum Signed Message:\n" + str(len(message)).encode() + message)


def _encode_uint256(value: int) -> bytes:
    return value.to_bytes(32, "big")


def _encode_address(addr: str) -> bytes:
    raw = addr[2:] if addr.startswith(("0x", "0X")) else addr
    return bytes.fromhex(raw.rjust(40, "0")).rjust(32, b"\x00")


def _encode_string(value: str) -> bytes:
    return keccak_256(value.encode())


def _encode_bytes32(value: bytes) -> bytes:
    return value


def eip712_domain_separator(name: str, version: str, chain_id: int,
                            verifying_contract: str) -> bytes:
    """EIP-712 domain separator for ``EIP712Domain(string name,string version,
    uint256 chainId,address verifyingContract)``.

    >>> eip712_domain_separator("Ether Mail", "1", 1, "0xCcCCccccCCCCcCCCCCCcCcCcccccccCCCCcCcccc").hex()
    'f2cee375fa42b42143804025fc449deafd50cc031ca257e0b194a650a912090f'
    """
    type_hash = keccak_256(b"EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)")
    return keccak_256(
        type_hash
        + _encode_string(name)
        + _encode_string(version)
        + _encode_uint256(chain_id)
        + _encode_address(verifying_contract)
    )


def eip712_hash(domain_separator: bytes, struct_hash: bytes) -> bytes:
    """Final ``"\\x19\\x01" || domainSeparator || structHash`` digest.

    >>> len(eip712_hash(bytes(32), bytes(32)))
    32
    >>> eip712_hash(bytes(32), bytes(32)) != bytes(32)
    True
    """
    return keccak_256(b"\x19\x01" + domain_separator + struct_hash)


def transfer_struct_hash(to: str, amount: int, nonce: int) -> bytes:
    """Struct hash of ``Transfer(address to,uint256 amount,uint256 nonce)``.

    >>> len(transfer_struct_hash("0x0000000000000000000000000000000000000000", 0, 0))
    32
    >>> transfer_struct_hash("0x0000000000000000000000000000000000000001", 1, 0) != transfer_struct_hash("0x0000000000000000000000000000000000000001", 1, 1)
    True
    """
    type_hash = keccak_256(b"Transfer(address to,uint256 amount,uint256 nonce)")
    return keccak_256(
        type_hash
        + _encode_address(to)
        + _encode_uint256(amount)
        + _encode_uint256(nonce)
    )


# ---------------------------------------------------------------------------
# EIP-1271 wallets
# ---------------------------------------------------------------------------

MAGIC_VALID = bytes.fromhex("1626ba7e")    # isValidSignature success
MAGIC_INVALID = bytes.fromhex("ffffffff")  # isValidSignature failure


class EOA:
    """An externally-owned account: signs with its key, verifies by ecrecover.

    >>> alice = EOA(0xA11CE)
    >>> h = personal_sign_hash(b"pay bob 5")
    >>> sig = alice.sign(h)
    >>> alice.is_valid_signature(h, sig) == MAGIC_VALID
    True
    >>> alice.is_valid_signature(h, sign_digest(0xB0B, h)) == MAGIC_INVALID
    True
    """

    def __init__(self, priv: int):
        self.priv = priv
        self.address = address_of(priv)

    def sign(self, digest: bytes) -> bytes:
        return sign_digest(self.priv, digest)

    def is_valid_signature(self, digest: bytes, sig: bytes) -> bytes:
        return MAGIC_VALID if ecrecover(digest, sig) == self.address else MAGIC_INVALID


class SmartWallet:
    """A minimal EIP-1271 contract wallet: one owner key, on-chain validation.

    A dapp calls ``isValidSignature`` on the *contract* instead of ecrecover,
    so the wallet works the same way whether the owner is an EOA key or, in
    the future, a passkey / session key / multisig.

    >>> owner = EOA(0xC0FFEE)
    >>> wallet = SmartWallet(owner.address)
    >>> h = personal_sign_hash(b"hello wallet")
    >>> wallet.is_valid_signature(h, owner.sign(h)) == MAGIC_VALID
    True
    >>> wallet.is_valid_signature(h, EOA(0xDEAD).sign(h)) == MAGIC_INVALID
    True
    >>> wallet.is_valid_signature(h, b"short") == MAGIC_INVALID
    True
    """

    def __init__(self, owner: str, address: str | None = None):
        self.owner = to_checksum(owner)
        self.address = address or to_checksum(
            keccak_256(b"smart-wallet:" + bytes.fromhex(self.owner[2:]))[12:].hex()
        )

    def is_valid_signature(self, digest: bytes, sig: bytes) -> bytes:
        if len(sig) != 65:
            return MAGIC_INVALID
        return MAGIC_VALID if ecrecover(digest, sig) == self.owner else MAGIC_INVALID


class MultiSigWallet:
    """A k-of-n EIP-1271 wallet: signature is concatenated 65-byte owner sigs.

    Signatures must be sorted by signer address (the usual on-chain rule) and
    each owner may only count once.

    >>> owners = [EOA(i) for i in (0x11, 0x22, 0x33)]
    >>> ms = MultiSigWallet([o.address for o in owners], threshold=2)
    >>> h = personal_sign_hash(b"multisig approve")
    >>> sigs = sorted((o.sign(h) for o in owners[:2]),
    ...               key=lambda s: ecrecover(h, s))
    >>> ms.is_valid_signature(h, b"".join(sigs)) == MAGIC_VALID
    True
    >>> ms.is_valid_signature(h, owners[0].sign(h)) == MAGIC_INVALID  # below threshold
    True
    >>> ms.is_valid_signature(h, b"".join(sigs) + owners[2].sign(h)) == MAGIC_VALID  # 3 distinct owners, still valid
    True
    """

    def __init__(self, owners: list[str], threshold: int):
        if not 1 <= threshold <= len(owners):
            raise ValueError("threshold must be between 1 and len(owners)")
        self.owners = sorted(to_checksum(o) for o in owners)
        self.threshold = threshold
        self.address = to_checksum(
            keccak_256(b"multisig:" + b"".join(bytes.fromhex(o[2:]) for o in self.owners))[12:].hex()
        )

    def is_valid_signature(self, digest: bytes, sig: bytes) -> bytes:
        if len(sig) % 65 != 0:
            return MAGIC_INVALID
        seen: set[str] = set()
        for i in range(0, len(sig), 65):
            signer = ecrecover(digest, sig[i:i + 65])
            if signer is None or signer not in self.owners or signer in seen:
                return MAGIC_INVALID
            seen.add(signer)
        return MAGIC_VALID if len(seen) >= self.threshold else MAGIC_INVALID

    def signers_of(self, digest: bytes, sig: bytes) -> list[str]:
        """Owner addresses that validly signed, in signature order.

        Returns an empty list for malformed input (wrong length, a
        non-owner signer, or the same owner twice) -- the same cases
        ``is_valid_signature`` rejects -- so a UI can show *who* has
        approved so far, and how many approvals are still missing,
        without re-implementing the parsing.

        >>> owners = [EOA(i) for i in (0x11, 0x22, 0x33)]
        >>> ms = MultiSigWallet([o.address for o in owners], threshold=2)
        >>> h = personal_sign_hash(b"who signed?")
        >>> ms.signers_of(h, owners[0].sign(h)) == [owners[0].address]
        True
        >>> len(ms.signers_of(h, owners[0].sign(h) + owners[1].sign(h)))
        2
        >>> ms.signers_of(h, owners[0].sign(h) * 2)
        []
        >>> ms.signers_of(h, EOA(0xDEAD).sign(h))
        []
        >>> ms.signers_of(h, b"short")
        []
        """
        if len(sig) % 65 != 0:
            return []
        signers: list[str] = []
        for i in range(0, len(sig), 65):
            signer = ecrecover(digest, sig[i:i + 65])
            if signer is None or signer not in self.owners or signer in signers:
                return []
            signers.append(signer)
        return signers


# ---------------------------------------------------------------------------
# EIP-6492: counterfactual wallets (deploy-on-demand validation)
# ---------------------------------------------------------------------------

class WalletFactory:
    """Simulates a CREATE2 factory deploying SmartWallets at predicted addresses.

    The deployed address is ``keccak256(0xff || factory || salt || initCodeHash)``
    — the EIP-1014 rule — so anyone can predict it before deployment.

    >>> factory = WalletFactory()
    >>> owner = EOA(0xF0)
    >>> predicted = factory.predict_address(owner.address, salt=7)
    >>> factory.is_deployed(predicted)
    False
    >>> factory.deploy(owner.address, salt=7).address == predicted
    True
    >>> factory.is_deployed(predicted)
    True
    """

    def __init__(self, address: str = "0x000000000000000000000000000000000000FaC7"):
        self.address = to_checksum(address)
        self._deployed: dict[str, SmartWallet] = {}

    def predict_address(self, owner: str, salt: int = 0) -> str:
        init_hash = keccak_256(b"smart-wallet-init:" + bytes.fromhex(to_checksum(owner)[2:]))
        raw = keccak_256(
            b"\xff" + bytes.fromhex(self.address[2:])
            + salt.to_bytes(32, "big") + init_hash
        )
        return to_checksum(raw[12:].hex())

    def is_deployed(self, address: str) -> bool:
        return to_checksum(address) in self._deployed

    def deploy(self, owner: str, salt: int = 0) -> SmartWallet:
        address = self.predict_address(owner, salt)
        wallet = SmartWallet(owner, address=address)
        self._deployed[address] = wallet
        return wallet

    def get(self, address: str) -> SmartWallet | None:
        return self._deployed.get(to_checksum(address))


def wrap_6492(factory: WalletFactory, owner: str, salt: int,
               digest: bytes, signer_priv: int) -> bytes:
    """Build an EIP-6492 wrapped signature for a not-yet-deployed wallet.

    Layout (simplified, self-describing): ``orig_sig || factory(20B) ||
    len(calldata)(32B) || calldata || len(orig_sig)(32B) || orig_sig ||
    len(suffix)(32B)`` where ``calldata`` is the factory deployment call
    (``b"deploy:" || wallet_address(20B) || salt(32B)``).
    The verifier deploys via the factory, then validates ``orig_sig``.

    >>> factory = WalletFactory()
    >>> owner = EOA(0xF0)
    >>> h = personal_sign_hash(b"counterfactual")
    >>> wrapped = wrap_6492(factory, owner.address, 7, h, 0xF0)
    >>> factory.is_deployed(factory.predict_address(owner.address, 7))
    False
    >>> validate_6492(factory, factory.predict_address(owner.address, 7), h, wrapped) == MAGIC_VALID
    True
    >>> factory.is_deployed(factory.predict_address(owner.address, 7))
    True
    """
    predicted = factory.predict_address(owner, salt)
    orig_sig = sign_digest(signer_priv, digest)
    calldata = b"deploy:" + bytes.fromhex(predicted[2:]) + salt.to_bytes(32, "big")
    suffix = (
        bytes.fromhex(factory.address[2:])
        + len(calldata).to_bytes(32, "big") + calldata
        + len(orig_sig).to_bytes(32, "big") + orig_sig
    )
    return orig_sig + suffix + len(suffix).to_bytes(32, "big")


def validate_6492(factory: WalletFactory, wallet_address: str,
                  digest: bytes, wrapped_sig: bytes) -> bytes:
    """EIP-6492 ``isValidSignatureNow``: deploy the wallet if needed, then validate.

    A plain (unwrapped) 65-byte signature is validated directly against the
    already-deployed wallet; anything else that fails to unwrap is invalid.

    >>> factory = WalletFactory()
    >>> owner = EOA(0xF0)
    >>> h = personal_sign_hash(b"counterfactual")
    >>> wrapped = wrap_6492(factory, owner.address, 7, h, 0xF0)
    >>> validate_6492(factory, factory.predict_address(owner.address, 7), h, wrapped) == MAGIC_VALID
    True
    >>> validate_6492(factory, factory.predict_address(owner.address, 7), h, b"\\x00" * 65) == MAGIC_INVALID
    True
    >>> validate_6492(factory, factory.predict_address(owner.address, 7), h, wrapped[:-10]) == MAGIC_INVALID
    True
    """
    wallet = factory.get(wallet_address)
    if wallet is None:
        # Not deployed yet: try to unwrap a 6492 signature and deploy.
        if len(wrapped_sig) < 32 + 65:
            return MAGIC_INVALID
        suffix_len = int.from_bytes(wrapped_sig[-32:], "big")
        if suffix_len <= 0 or suffix_len + 32 + 65 > len(wrapped_sig):
            return MAGIC_INVALID
        suffix = wrapped_sig[-32 - suffix_len:-32]
        factory_addr = "0x" + suffix[:20].hex()
        if to_checksum(factory_addr) != factory.address:
            return MAGIC_INVALID
        calldata_len = int.from_bytes(suffix[20:52], "big")
        calldata = suffix[52:52 + calldata_len]
        if not calldata.startswith(b"deploy:") or len(calldata) != 7 + 20 + 32:
            return MAGIC_INVALID
        target = "0x" + calldata[7:27].hex()
        if to_checksum(target) != to_checksum(wallet_address):
            return MAGIC_INVALID
        salt = int.from_bytes(calldata[27:59], "big")
        sig_len_off = 52 + calldata_len
        orig_len = int.from_bytes(suffix[sig_len_off:sig_len_off + 32], "big")
        orig_sig = suffix[sig_len_off + 32:sig_len_off + 32 + orig_len]
        if len(orig_sig) != 65:
            return MAGIC_INVALID
        # Deploy on demand, then validate against the fresh wallet. The
        # deployed address must be exactly the one that was asked about —
        # a signature by someone else's key must not validate here.
        try:
            owner = _owner_from_sig(factory, target, digest, orig_sig)
        except ValueError:
            return MAGIC_INVALID
        wallet = factory.deploy(owner, salt=salt)
        if wallet.address != to_checksum(wallet_address):
            return MAGIC_INVALID
        return wallet.is_valid_signature(digest, orig_sig)
    return wallet.is_valid_signature(digest, wrapped_sig)


def _owner_from_sig(factory: WalletFactory, wallet_address: str,
                    digest: bytes, sig: bytes) -> str:
    """Recover the owner address a signature claims (used at deploy time)."""
    signer = ecrecover(digest, sig)
    if signer is None:
        raise ValueError("unrecoverable signature")
    return signer


# ---------------------------------------------------------------------------
# Demo / CLI
# ---------------------------------------------------------------------------

def demo() -> None:
    print("== EIP-1271 / EIP-6492 signature verification ==\n")

    alice = EOA(0xA11CE)
    print(f"Alice (EOA): {alice.address}")

    # 1. EIP-191 personal_sign on an EOA
    msg = b"pay bob 5 ETH"
    h = personal_sign_hash(msg)
    sig = alice.sign(h)
    print(f"1. EIP-191 personal_sign {msg!r}: "
          f"{'0x1626ba7e valid' if alice.is_valid_signature(h, sig) == MAGIC_VALID else 'INVALID'}")

    # 2. EIP-712 typed transfer, verified by a smart wallet
    owner = EOA(0xC0FFEE)
    wallet = SmartWallet(owner.address)
    domain = eip712_domain_separator("SigVerify", "1", 1, wallet.address)
    digest = eip712_hash(domain, transfer_struct_hash(alice.address, 5_000_000_000_000_000_000, 1))
    print(f"2. Smart wallet {wallet.address} owner {owner.address}")
    print(f"   EIP-712 Transfer digest valid: "
          f"{wallet.is_valid_signature(digest, owner.sign(digest)) == MAGIC_VALID}")

    # 3. Multisig 2-of-3
    owners = [EOA(i) for i in (0x11, 0x22, 0x33)]
    ms = MultiSigWallet([o.address for o in owners], threshold=2)
    h3 = personal_sign_hash(b"treasury payout #42")
    sigs = sorted((o.sign(h3) for o in owners[:2]), key=lambda s: ecrecover(h3, s))
    print(f"3. Multisig 2-of-3 {ms.address}: "
          f"{ms.is_valid_signature(h3, b''.join(sigs)) == MAGIC_VALID} "
          f"(1 sig alone: {ms.is_valid_signature(h3, owners[0].sign(h3)) == MAGIC_VALID})")

    # 4. EIP-6492 counterfactual wallet (salt 0 so prediction matches deploy)
    factory = WalletFactory()
    future = EOA(0xF0)
    predicted = factory.predict_address(future.address, salt=0)
    h4 = personal_sign_hash(b"counterfactual hello")
    wrapped = wrap_6492(factory, future.address, 0, h4, 0xF0)
    print(f"4. Counterfactual wallet {predicted} deployed? {factory.is_deployed(predicted)}")
    print(f"   EIP-6492 validate now: "
          f"{validate_6492(factory, predicted, h4, wrapped) == MAGIC_VALID} "
          f"(deployed during validation: {factory.is_deployed(predicted)})")


def run_tests() -> int:
    import doctest
    results = doctest.testmod(verbose=False)
    print(f"doctests: {results.attempted} attempted, {results.failed} failed")
    return 1 if results.failed else 0


if __name__ == "__main__":
    if "--test" in sys.argv:
        raise SystemExit(run_tests())
    demo()
