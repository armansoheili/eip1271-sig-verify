# eip1271-sig-verify

EIP-1271 / EIP-6492 smart-contract wallet signature verification, in pure Python — no dependencies.

An EOA proves "I signed this" with `ecrecover`. A contract wallet can't do that, so dapps call `isValidSignature(bytes32 hash, bytes signature)` on the wallet contract itself (EIP-1271), which returns the magic value `0x1626ba7e` when the signature is valid and `0xffffffff` when it isn't. This repo simulates that whole flow, including EIP-6492 universal validation for counterfactual wallets that haven't been deployed yet.

## What it covers

- **EIP-191 `personal_sign`** — `"\x19Ethereum Signed Message:\n" + len + message` digests.
- **EIP-712 typed data** — domain separator + struct hash + `"\x19\x01"` digest. The domain separator is verified against the canonical "Ether Mail" spec example (`0xf2cee375…`).
- **EIP-1271 wallets**
  - `SmartWallet` — one owner key, validated on-chain style.
  - `MultiSigWallet` — k-of-n threshold over concatenated 65-byte owner signatures (sorted by signer, no double-counting).
- **EIP-6492 counterfactual wallets** — `WalletFactory` predicts a wallet's CREATE2 address before deployment; `wrap_6492` builds a wrapped signature carrying the factory + deployment calldata; `validate_6492` deploys the wallet on demand and *then* validates the inner signature. A signature by the wrong key never validates, even though deployment happens first.
- **Self-contained crypto** — Keccak-256 sponge and secp256k1 arithmetic (sign, `ecrecover`, EIP-55 checksums) written from scratch, verified against known test vectors (Keccak empty/`"abc"`/`"test"`, private key 1 → `0x7E5F4552091A69125d5DfCb7b8C2659029395Bdf`, EIP-55 vectors).

## Usage

```bash
python eip1271.py --demo    # EOA, smart wallet, multisig, counterfactual walkthrough
python eip1271.py --test    # 58 doctests
```

## Example

```python
from eip1271 import EOA, SmartWallet, personal_sign_hash, MAGIC_VALID

owner = EOA(0xC0FFEE)
wallet = SmartWallet(owner.address)

digest = personal_sign_hash(b"hello wallet")
wallet.is_valid_signature(digest, owner.sign(digest)) == MAGIC_VALID  # True
```

## Fidelity note

The EIP-6492 *flow* (deploy-if-needed, then validate) is modelled faithfully, but the wrapped signature's wire format is a simplified self-describing layout (a trailing 32-byte suffix-length field) instead of the EIP's exact `abi.encode` suffix, so the code stays readable without an ABI codec. Magic values and validation semantics are exact.
