# Cryptographic Timestamp Proof — paper_esperet-2025-flow-reconfiguration (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_esperet-2025-flow-reconfiguration (v3)`
- **Proof Package Generated:** `2026-12-23 03:39:19 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `1a76fd40063bce8a83668c7d84023b452f8fed63b7fd04b62a5f89459a2fbd68`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:39:11 UTC** (signed by DigiCert, serial `0xB30739244E2517EF10A94C1109FEACED`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:39 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Esperet_et_al_2025_flow_reconfiguration_k40_v3_frozen.pdf` | 803,426 | `62bfa4df3314dfb3ac0557f9b9998200d9ab381a3586b88ff6717c5651597f27` |
| `Goel_Esperet_et_al_2025_flow_reconfiguration_k40_v3.tex` | 102,868 | `eb16f8cfe0e7f508571dc68fc7765cb86b6cfd4ad7594fc20e82930db5a5c8a9` |
| `Goel_Esperet_et_al_2025_flow_reconfiguration_k40_v3_source.zip` | 42,405 | `6f4f6e98f10c4d40fb441bcd727b224d282a1dafb98acbc1948931da13b778b2` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `1a76fd40063bce8a83668c7d84023b452f8fed63b7fd04b62a5f89459a2fbd68`) at **`2026-12-23 03:39:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Esperet_et_al_2025_flow_reconfiguration_k40_v3_frozen.pdf.tsr` certifies `Goel_Esperet_et_al_2025_flow_reconfiguration_k40_v3_frozen.pdf` (SHA-256 `62bfa4df3314dfb3ac0557f9b9998200d9ab381a3586b88ff6717c5651597f27`) at **`2026-12-23 03:39:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `1a76fd40063bce8a83668c7d84023b452f8fed63b7fd04b62a5f89459a2fbd68`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Esperet_et_al_2025_flow_reconfiguration_k40_v3_frozen.pdf.ots` certifies `Goel_Esperet_et_al_2025_flow_reconfiguration_k40_v3_frozen.pdf` (SHA-256 `62bfa4df3314dfb3ac0557f9b9998200d9ab381a3586b88ff6717c5651597f27`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550727
- **GitHub:** https://github.com/david44hello/paper_esperet-2025-flow-reconfiguration/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550727`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_esperet-2025-flow-reconfiguration/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_esperet-2025-flow-reconfiguration`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Esperet_et_al_2025_flow_reconfiguration_k40_v3_frozen.pdf` and `Goel_Esperet_et_al_2025_flow_reconfiguration_k40_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
