# Multi-Kernel Statement Verification Certificate

- **Base Lean Commit (`HEAD` at run):** `0a936f79f9d3d75a15f1ffb591494bc3b8f3c951`
- **Toolchain:** `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Verdict:** `PASS` (`7/7` statement–proof pairs verified across 4 independent kernel checkers)

Each `*Statement.lean` contract imports **only Mathlib** (zero internal `InfoGeometry` imports) and is proven from internal `.olean`-built owners in `*Proved.lean`.

## Independent Kernel Check Matrix

| Contract | Claim & Proof Theorem | `leanchecker --fresh` | `leanchecker-paranoid --fresh` | `con-leche --verified` | `con-ron --verified` |
| :--- | :--- | :---: | :---: | :---: | :---: |
| Kato–Bruhat Horizon Involution Order Parameter | `InfoGeometry.Statements.KatoBruhatHorizonClaim` / `InfoGeometry.Statements.kato_bruhat_horizon_proved` | ✓ (95.3s) | ✓ (113.7s) | ✓ (1283 decls) | ✓ (1283 decls) |
| Global Iwasawa KAN DeWitt–Poincaré Metric | `InfoGeometry.Statements.IwasawaDeWittPoincareClaim` / `InfoGeometry.Statements.iwasawa_dewitt_poincare_proved` | ✓ (161.1s) | ✓ (181.1s) | ✓ (16544 decls) | ✓ (16544 decls) |
| Chiral Krein Isotropy & Cl(1,1) Pseudoscalar | `InfoGeometry.Statements.ChiralKreinIsotropyClaim` / `InfoGeometry.Statements.chiral_krein_isotropy_proved` | ✓ (114.1s) | ✓ (135.3s) | ✓ (6975 decls) | ✓ (6975 decls) |
| Masked Unbalanced Sinkhorn, Convolution & Backfit NMU | `InfoGeometry.Statements.MaskedUnbalancedSinkhornClaim` / `InfoGeometry.Statements.masked_unbalanced_sinkhorn_proved` | ✓ (290.3s) | ✓ (350.5s) | ✓ (11943 decls) | ✓ (11943 decls) |
| Weyl–Heisenberg & O(5,5)/Spin(5,5)/Pin⁻(5,5) Generators | `InfoGeometry.Statements.WeylHeisenbergPin55GeneratorsClaim` / `InfoGeometry.Statements.weyl_heisenberg_pin55_generators_proved` | ✓ (176.4s) | ✓ (212.7s) | ✓ (12666 decls) | ✓ (12666 decls) |
| Twin-Waves Krein Pairing & Metriplectic/SL(2,ℂ) Loxodromic Modes | `InfoGeometry.Statements.TwinWavesLoxodromicClaim` / `InfoGeometry.Statements.twin_waves_loxodromic_proved` | ✓ (151.0s) | ✓ (176.4s) | ✓ (14545 decls) | ✓ (14545 decls) |
| Dirac–Walecka Nuclear Matter & Circular Chiral Lightcone | `InfoGeometry.Statements.DiracNuclearMatterLightconeClaim` / `InfoGeometry.Statements.dirac_nuclear_matter_lightcone_proved` | ✓ (339.4s) | ✓ (393.4s) | ✓ (15090 decls) | ✓ (15090 decls) |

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
| `lean/InfoGeometry/Statements/WeylHeisenbergPin55GeneratorsStatement.lean` | Pure-Mathlib statement | `ac9654c75099b4a482e471c33470e08296c182003f1616895146b8ab4b1c8ad6` |
| `lean/InfoGeometry/Statements/WeylHeisenbergPin55GeneratorsProved.lean` | Proved bridge | `b5f675f04bbc4348ed5bb6b678ce6c4b3454ec7ec04395b9c04368cd90d44778` |
| `lean/InfoGeometry/Statements/TwinWavesLoxodromicStatement.lean` | Pure-Mathlib statement | `ff3d25e46ad689117b654b1d887c807a7c6b48e897167590cc69421a4fdf6fc7` |
| `lean/InfoGeometry/Statements/TwinWavesLoxodromicProved.lean` | Proved bridge | `59a1a7e29fc9f8470193392b83e1a9906cf12f350aa76a83e4294dce917e448e` |
| `lean/InfoGeometry/Statements/DiracNuclearMatterLightconeStatement.lean` | Pure-Mathlib statement | `1c6c5ae8aa91b112d996de38ed3e43635c7ea3c191de89bf595db76de157385f` |
| `lean/InfoGeometry/Statements/DiracNuclearMatterLightconeProved.lean` | Proved bridge | `66ee3d3cf84423027185e7362b78d2bd09971592f1430c4db4c96014db7cadd6` |
