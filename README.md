# The Esperet-Hendrey-Lagoutte-Marseloo-Norin-Steiner (2025) flow reconfiguration problem: a positive answer (k = 40)

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/KEFAV.FHFRT  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25550727  
**Hexagon:** https://hexagonmath.org/2611.01150  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.24572033  
**Expanded Version (with further results):** https://hexagonmath.org/2611.01084 (https://doi.org/10.5281/zenodo.23824039)  
**Cryptographic Timestamps:** https://github.com/david44hello/paper_esperet-2025-flow-reconfiguration/tree/main/timestamps

## Summary

Given an oriented finite multigraph G and an abelian group Gamma, a nowhere-zero Gamma-flow assigns each edge a value in Gamma \ {0} with equal incoming and outgoing sums at every vertex. The reconfiguration graph F(G, Gamma) connects two nowhere-zero Gamma-flows when the support of their difference is a cycle; write M_k(G) = F(G, Z_k), and let I_k(G) be the analogous graph on integer flows F with 1 <= |F(e)| <= k - 1 on every edge. Problem 1.2 of Esperet, Hendrey, Lagoutte, Marseloo, Norin, and Steiner (2025) asked whether a uniform integer k >= 5 independent of G makes I_k(G) connected for every finite bridgeless loopless multigraph G. We answer Problem 1.2 positively: I_k(G) is connected for every finite bridgeless loopless multigraph G (and M_k(G) is connected with loops allowed) whenever k is a positive multiple of 40, 48, or 66 — in particular for k = 40. We also prove that F(G, Gamma) is connected for every finite bridgeless multigraph G and every finite abelian group Gamma that is not cyclic of prime-power order and whose order has a divisor d with 4 <= d <= |Gamma|/10 (in particular every abelian group of order 40).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_esperet-2025-flow-reconfiguration/tree/v1.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-11-29-000006` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000006&version=1 registers 6 selected statements, covering Theorem 1.1(a)–(b), k = 40, Theorem 1.2, orders 40, 44, 48, and 50, and Theorem 1.3, on tag https://github.com/david44hello/paper_esperet-2025-flow-reconfiguration/tree/v1.01/lean ). All 66 checked statements (Theorems 1.1–1.4 and 3.8, Lemmas 2.1–2.2, 2.4, 2.6–2.7, 3.2, 3.4, 3.6, 3.9, 3.11, 4.1–4.8, 5.1, and 6.1–6.2, Corollaries 2.3 and 2.8, Remarks 5.2 and 6.3, and supporting statements) are proved unconditionally using only Lean's three standard axioms.

## Contents

- `paper/Goel_Esperet_et_al_2025_flow_reconfiguration_k40_v3.pdf` — Focused preprint (v3, 25 pages).
- `paper/tex/` — Complete LaTeX source (`Goel_Esperet_et_al_2025_flow_reconfiguration_k40_v3.tex` and `figs/`).
- `lean/` — Unconditional Lean 4 formalization (unchanged from tag `v1.01`; tag `v1.00` holds the 66-declaration standalone comparison snapshot). See `lean/README.md` for details and verification instructions.
- `comparator/` — Independent Lean challenge statements and comparator configuration checking `lean/` (unchanged from tag `v1.01`).
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization and comparator code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (49 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 20:38:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980983** (`2026-12-20 21:32:39 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:39:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
