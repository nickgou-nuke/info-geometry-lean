# Multi-Kernel Statement Verification Certificate

- **Base Lean Commit (`HEAD` at run):** `1081ee72b20080549fc46b7deab1cdfdef1c2975`
- **Toolchain:** `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Verdict:** `PASS` (`4/4` statement–proof pairs verified across 4 independent kernel checkers)

Each `*Statement.lean` contract imports **only Mathlib** (zero internal `InfoGeometry` imports) and is proven from internal `.olean`-built owners in `*Proved.lean`.

## Independent Kernel Check Matrix

| Contract | Claim & Proof Theorem | `leanchecker --fresh` | `leanchecker-paranoid --fresh` | `con-leche --verified` | `con-ron --verified` |
| :--- | :--- | :---: | :---: | :---: | :---: |
| Kato–Bruhat Horizon Involution Order Parameter | `InfoGeometry.Statements.KatoBruhatHorizonClaim` / `InfoGeometry.Statements.kato_bruhat_horizon_proved` | ✓ (94.4s) | ✓ (112.3s) | ✓ (1283 decls) | ✓ (1283 decls) |
| Global Iwasawa KAN DeWitt–Poincaré Metric | `InfoGeometry.Statements.IwasawaDeWittPoincareClaim` / `InfoGeometry.Statements.iwasawa_dewitt_poincare_proved` | ✓ (160.2s) | ✓ (178.1s) | ✓ (16544 decls) | ✓ (16544 decls) |
| Chiral Krein Isotropy & Cl(1,1) Pseudoscalar | `InfoGeometry.Statements.ChiralKreinIsotropyClaim` / `InfoGeometry.Statements.chiral_krein_isotropy_proved` | ✓ (114.1s) | ✓ (134.9s) | ✓ (6975 decls) | ✓ (6975 decls) |
| Masked Unbalanced Sinkhorn, Convolution & Backfit NMU | `InfoGeometry.Statements.MaskedUnbalancedSinkhornClaim` / `InfoGeometry.Statements.masked_unbalanced_sinkhorn_proved` | ✓ (298.5s) | ✓ (354.1s) | ✓ (11943 decls) | ✓ (11943 decls) |

## Source SHA-256 Hashes Verified

| File | Role | SHA-256 |
| :--- | :--- | :--- |
| `lean/InfoGeometry/Statements/KatoBruhatHorizonStatement.lean` | Pure-Mathlib statement | `471e59fc3792f148853d2c9d6c7fc4d308dc4e5fbc61e51361354d636e85ff62` |
| `lean/InfoGeometry/Statements/KatoBruhatHorizonProved.lean` | Proved bridge | `116eba914e1cd7ffbe9d0c8a90a3c8966d7ce27bde5649d55fcd9deb8c8554af` |
| `lean/InfoGeometry/Statements/IwasawaDeWittPoincareStatement.lean` | Pure-Mathlib statement | `9d0253e395d37e99b996054954d19236992cb4f9df944dbf24e73104cf23445c` |
| `lean/InfoGeometry/Statements/IwasawaDeWittPoincareProved.lean` | Proved bridge | `ed64dca5f56dab71e3172c2982e9d8b8c699ce1f7bc36539d1c4738e2e292c8e` |
| `lean/InfoGeometry/Statements/ChiralKreinIsotropyStatement.lean` | Pure-Mathlib statement | `467769a68949dd6044f88b76147bf0ab2364f4e53ed1ec635274bce3280c23b9` |
| `lean/InfoGeometry/Statements/ChiralKreinIsotropyProved.lean` | Proved bridge | `9536015f6aa86905f9f0c70a222aac8b8d4175e1a7ed5b68fc68d4112faf4467` |
| `lean/InfoGeometry/Statements/MaskedUnbalancedSinkhornStatement.lean` | Pure-Mathlib statement | `0099f045dc0c152ab73bdac57541ef2fd6ae043c103ba2f06211c55f0002ce80` |
| `lean/InfoGeometry/Statements/MaskedUnbalancedSinkhornProved.lean` | Proved bridge | `3a9b49604550fb8888c4991d840dd22561463e0c4c076aa3ab5c8734a858ac22` |
