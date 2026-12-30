# Optimal Odd-Length Type-II Binary Z-Complementary Pairs (N = 67..113), Equal-Length Even Almost-Complementary Pairs (M = 48, 56), and Pure Init-Only Lean 4.36.0 Formalization

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20(Init%20only)-0B7A75.svg)](lean/)

Verified dataset, mathematical manuscript, standalone verification scripts, and pure `Init`-only Lean 4.36.0 formalization (**137 public theorems**, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only) for optimal odd-length Type-II binary Z-complementary pairs (OB-ZCPs; Katz-Lee-Trunov Question 4.4) and equal-length even almost-complementary pairs (Katz-Lee-Trunov Question 4.6).

![Optimal Odd-Length Type-II Binary ZCP Landscape N = 3..115](figures/fig1_obzcp_coverage_landscape.png)

## Headline Results

1. **Seven Newly Constructed Optimal Odd-Length Type-II OB-ZCPs (`N = 67, 69, 73, 95, 97, 111, 113`):**
   - Every pair achieves exact Type-II optimality (`Z = (N + 1) / 2`, `C(u) = 0` for all `m + 1 <= u <= 2m`, and `|C(u)| = 2` for every `1 <= u <= m`) via uneven almost-complementary seeds `(x, y)` of lengths `(m, m + 1)` and the concatenation step `A = x || y`, `B = x || (-y)` of **Gu, Zhou, Wang, & Fan (`arXiv:2004.05351`, Theorem 1)**.
   - Four earlier optimal odd-length witnesses (`N = 55, 57, 59, 61`) originated in an earlier unpublished stage of this same project and are consolidated, certified in Lean 4.36.0, and published here for the first time alongside the seven newly constructed lengths. Together with known lengths `N = 3..53` and Golay neighbors `2G +/- 1`, the continuous verified optimal run now spans **`N = 3..69`** (34 consecutive odd lengths), with **43 verified odd lengths** through `N = 113` (`data/all_witnesses_3_to_113.jsonl`).
   - **Z-optimal vs. optimal disclosure at `N = 67`:** Earlier published constructions by Shen et al. (2019, `2^m + 3`), Tian, Yang, & Wang (2021, `2020EAL2069`, `2^a 10^b 26^c + 3`), Lin et al. (2023, `JEIT220014`, `2^a 10^b 26^c + 3`), and `2022EAL2071` (`2G + 3`) cover `N = 67` with **Z-optimal** (sidelobes 2 or 6) pairs only; what is newly established here is **full optimality** (`|C(u)| = 2` everywhere outside the ZCZ).
   - **All published templates tested:** Against `2G - 1`, `2G + 1`, `G - 1`, `G + 1`, `2^a 10^b 26^c - 3` (`a >= 1`), `2^a 10^b 26^c + 3`, `2G + 3`, `2^m + 3`, `2^m + 7` (Sun 2026, `DOI: 10.12677/aam.2026.1510399`, Z-optimal only, covering `N = 71`), and `10^b + 1` (Adhikary et al. `arXiv:1909.10204`, non-Z-optimal at `101`), none of `67, 69, 73, 95, 97, 111, 113` is covered by any published optimal template.
2. **Equal-Length Even Almost-Complementary Pairs (Katz-Lee-Trunov Question 4.6):**
   - Applying the gap-2 bridge `M = 2m + 2` to classical skew-symmetric gap-2 / Turyn sequence inputs (`TS(t)` constructed by Turyn; enumerated for `t < 43` by Edmondson, Seberry, & Anderson 1994) yields valid single-defect even almost-complementary pairs (`C(u) = 0` for all `1 <= u < M` except `u = M / 2` where `C(M / 2) = +/- 2`) across **`M = 8, 12, 16, 20, 24, 28, 48, 56`**.
   - Relative to KLT's reported `{2, 4, 6, 12, 24}` (their search stopped at `M = 26` and left Golay lengths such as `20` unsettled), this explicitly extends KLT's reported set at **`M = 28`**, **`M = 48`**, and **`M = 56`** (`M = 48, 56` are stored in `data/even_acp_48_56.jsonl` and machine-certified in Lean 4.36.0 as `even_acp48_valid` and `even_acp56_valid`).
3. **Pure Init-Only Lean 4.36.0 Formalization (`lean/`):**
   - Compiles from scratch with **zero Mathlib**, **zero external dependencies**, **zero `sorry`**, **zero `native_decide`**, and **137/137 public theorems** using standard axioms only (`Classical.choice`, `Quot.sound`, `propext`).
   - Formalizes `concat_optimal_typeII_obzcp` (Gu et al. Theorem 1), `gap2_doubling` (`4m + 3`), `single_defect_extension` (`4m + 5`), `gap2_to_single_defect_even_acp`, `n5_zopt_is_sym_concat`, `not IsSymConcat` orbit exclusion for `4k +/- 1` midpoint pairs (Liu, Parampalli, & Guan 2014), three conditional endpoint impossibility theorems for literal 3-entry deletions, and all concrete witness certificates (`obzcp55_valid`..`obzcp113_valid`, `even_acp48_valid`, `even_acp56_valid`).
4. **Non-Concatenation Census (`N = 3..15`) & Literal 3-Entry Deletion Audit:**
   - Exact canonical optimal class counts `(concat, non-concat)` for `N = 3..15`: `(1, 0), (3, 0), (7, 2), (18, 10), (21, 17), (43, 45), (86, 89)` (reproducible via `verification/verify_nonconcat_census.py`).
   - Deduplicated literal 3-entry deletion audit across `678.1B` distinct per-source pairs (`L >= 40`) yields `16` optimal hits at `L = 32` (`N = 29`) and `0` optimal hits across the complete Borwein-Ferguson Golay census at `L = 40, 52, 64, 80` and tested structured families at `L = 100, 104`. This is a computational audit of literal 3-entry deletion only and **does not refute** the paywalled paper of Chen & Li (SPIE 2023, `DOI: 10.1117/12.3012111`); lengths `61, 77, 101` retain a conservative bibliographic caveat.

![Exact Autocorrelation Profiles, Non-Concatenation Census, and KLT Q4.6 Pairs](figures/fig2_autocorrelation_and_nonconcat.png)

## Supporting Results: Open Periodic Golay Pairs (`< 300`)

In `paper/MANUSCRIPT.md` (Section 4) and `paper/MULTIPLIERS.md`, we also record supporting results on open periodic Golay pairs (PGPs) below order 300 (historical frontier as of 2026-12-30: `170, 178, 218, 234, 250, 274, 290, 298`, noting that `arXiv:2612.12658` Table 3 still lists `106` as open even though the published length-106 pair is directly verified):

- Ordinary common multipliers up to arbitrary affine shift are restricted to `{1, 69}` at `v = 170`, `{1}` at `v = 178`, and `{1, 45, 63}` at `v = 218`, where odd-order exclusions at `178` (order `11`) and `218` (orders `9, 27`) are credited to prior work in `vatskishan03/Hadamard` (last pushed 2026-11-06; which also excludes order `17` at `274` and order `37` at `298`).
- A symmetric PGP corollary excludes `W(-j) = W(j)` at `v = 2p` for primes `p = 1 (mod 4), p >= 13`, noting that `p = 53` (`v = 106`) is already implied by Yi Yu (`DOI: 10.5281/zenodo.24801761`, 2026-12-03) and disclosing that Balonin & Dokovic (2015, `DOI: 10.15217/issn1684-8853.2015.3.16`) was not inspected in full.

## Repository Layout

| Path | Description |
|---|---|
| `paper/MANUSCRIPT.md` | Full mathematical manuscript, witness tables, proofs, and open boundaries |
| `paper/MULTIPLIERS.md` | Supporting Gaussian-cyclotomic PGP ordinary-multiplier note (with arbitrary-shift closure) |
| `data/all_witnesses_3_to_113.jsonl` | All 43 verified optimal odd-length Type-II OB-ZCPs (`N = 3..113`) |
| `data/new_7_open_witnesses.jsonl` | The 7 newly constructed optimal Type-II OB-ZCPs (`N = 67, 69, 73, 95, 97, 111, 113`) |
| `data/new_7_open_seeds.jsonl` | Exact uneven almost-complementary seeds `(x, y)` for all 7 new lengths |
| `data/even_acp_48_56.jsonl` | KLT Question 4.6 even almost-complementary pairs at `M = 48, 56` |
| `data/records.csv` | Tabular index of all 43 verified odd lengths (`N = 3..113`) |
| `data/sources.md` | Complete prior-art bibliography, template table, and bibliographic disclosures |
| `lean/` | Pure `Init`-only Lean 4.36.0 project (`lakefile.toml`, `lean-toolchain`, `build.sh`, 4 modules) |
| `verification/` | Standalone Python verifiers (`verify_all.py`, `negative_controls.py`, `verify_nonconcat_census.py`) |
| `figures/` | Publication figures (`fig1`, `fig2`, both `<= 150 KB`) and self-contained generator `make_figures.py` |
| `SHA256SUMS` | SHA-256 checksum manifest covering all non-manifest repository files |

## Independent Reproduction

```bash
# 1. Verify all 43 OB-ZCPs, 7 new seeds, Lean bit-for-bit alignment, and M = 8..56 even ACPs
python3 verification/verify_all.py

# 2. Run 12 hostile negative controls (confirming strict rejection of invalid/suboptimal/duplicate inputs)
python3 verification/negative_controls.py

# 3. Independently re-enumerate the N = 3..15 canonical optimal non-concatenation census
python3 verification/verify_nonconcat_census.py

# 4. Rebuild pure Init-only Lean 4.36.0 project and audit #print axioms across all 137 public theorems
(cd lean && bash build.sh)

# 5. Verify SHA-256 integrity manifest
shasum -a 256 -c SHA256SUMS
```

## License

Released under the [MIT License](LICENSE).
