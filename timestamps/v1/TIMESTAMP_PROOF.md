# Cryptographic Timestamp Proof — paper_integral-mumford-tate-mixed-motives (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_integral-mumford-tate-mixed-motives (v1)`
- **Proof Package Generated:** `2026-12-20 19:55:09 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b1ef8ba34b6e5adc5cf9cdda0b3e590015142121bca6a8c9677d831e81b8c7a8`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 19:55:08 UTC** (signed by DigiCert, serial `0x9682FEFC79026E363CBEF2F133B6FB9B`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #980979 at 2026-12-20 20:49:05 UTC** (block hash `0000000000000000000084c29879c148b28a27eaec27a1a9178274d0fd71a40d`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `integral_mumford_tate_mixed_motives_v1.pdf` | 587,886 | `dda48c8ddf2543158dc8af7530b2231e11ba4d1a9d19147aa879f36d809820c8` |
| `integral_mumford_tate_mixed_motives.tex` | 60,412 | `bcb0914938457c7749349a440708e4c55531f7e2ab41e9b8925f3f93ca3f8de3` |
| `integral_mumford_tate_mixed_motives_v1_source.zip` | 22,294 | `23bb18a0c6effc4d685fab8ebf018933258137884b8c5c8a5926ca7857e6c82a` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b1ef8ba34b6e5adc5cf9cdda0b3e590015142121bca6a8c9677d831e81b8c7a8`) at **`2026-12-20 19:55:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `integral_mumford_tate_mixed_motives_v1.pdf.tsr` certifies `integral_mumford_tate_mixed_motives_v1.pdf` (SHA-256 `dda48c8ddf2543158dc8af7530b2231e11ba4d1a9d19147aa879f36d809820c8`) at **`2026-12-20 19:55:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b1ef8ba34b6e5adc5cf9cdda0b3e590015142121bca6a8c9677d831e81b8c7a8`) — **Confirmed in Bitcoin block #980979 at `2026-12-20 20:49:05 UTC`** (block `0000000000000000000084c29879c148b28a27eaec27a1a9178274d0fd71a40d`).
- **OpenTimestamps (`.ots`):** `integral_mumford_tate_mixed_motives_v1.pdf.ots` certifies `integral_mumford_tate_mixed_motives_v1.pdf` (SHA-256 `dda48c8ddf2543158dc8af7530b2231e11ba4d1a9d19147aa879f36d809820c8`) — **Confirmed in Bitcoin block #980979 at `2026-12-20 20:49:05 UTC`** (block `0000000000000000000084c29879c148b28a27eaec27a1a9178274d0fd71a40d`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25461764
- **GitHub:** https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25461764`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives/tree/v1`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_integral-mumford-tate-mixed-motives`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_integral-mumford-tate-mixed-motives (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `integral_mumford_tate_mixed_motives_v1.pdf` and `integral_mumford_tate_mixed_motives_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
