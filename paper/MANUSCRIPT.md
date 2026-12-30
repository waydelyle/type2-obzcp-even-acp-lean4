# Optimal Odd-Length Type-II Binary Z-Complementary Pairs (N = 67 to 113), Equal-Length Even Almost-Complementary Pairs (M = 48, 56), and a Pure Init-Only Lean 4.36.0 Formalization

**Author:** Wayde Lyle (Independent, Isle of Man; ORCID `0009-0002-3379-4540`)
**Date:** 2026-12-30

---

## Abstract

We present verified constructions, structural characterizations, exhaustive enumerations, and a pure `Init`-only Lean 4.36.0 formalization (137 public theorems, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only) for optimal odd-length Type-II binary Z-complementary pairs (OB-ZCPs, equivalent to Katz-Lee-Trunov Question 4.4) and equal-length even almost-complementary pairs (Katz-Lee-Trunov Question 4.6):

1. **Seven Newly Constructed Optimal Odd-Length Type-II OB-ZCPs (`N = 67, 69, 73, 95, 97, 111, 113`):** Every pair achieves exact Type-II optimality (`Z = (N + 1) / 2`, `C(u) = 0` for all `m + 1 <= u <= 2m`, and `|C(u)| = 2` for every `1 <= u <= m`). Combined with four optimal witnesses (`N = 55, 57, 59, 61`) that originated in an earlier unpublished stage of this same project and are consolidated and published here for the first time, the continuous verified run of optimal odd-length Type-II OB-ZCPs is extended from `N = 3..53` (Gu et al., 2021) to **`N = 3..69`** (34 consecutive odd lengths), with 43 verified odd lengths through `N = 113`. At `N = 67`, earlier published constructions by Shen et al. (2019), Tian, Yang, & Wang (2021), Lin et al. (2023), and `2022EAL2071` achieve Z-optimality (sidelobes 2 or 6) rather than full optimality (`|C(u)| = 2` everywhere outside the ZCZ); full optimality at `N = 67` is newly established here.
2. **Equal-Length Even Almost-Complementary Pairs (Katz-Lee-Trunov Question 4.6):** A short algebraic bridge (`M = 2m + 2`) from classical skew-symmetric gap-2 / Turyn sequence inputs produces explicit equal-length even almost-complementary pairs with a single nonzero lag `d = M / 2` of value `+/- 2` across **`M = 8, 12, 16, 20, 24, 28, 48, 56`**. Separating lengths previously reported by Katz, Lee, & Trunov (`{2, 4, 6, 12, 24}`, with their search reaching `M = 26` and leaving Golay lengths such as `20` unsettled), this explicitly extends their reported set at `M = 28`, `M = 48`, and `M = 56` (with `M = 48, 56` machine-certified in Lean 4.36.0).
3. **Algebraic Bridges, Non-Concatenation Classification (`N = 3..15`), and Literal 3-Entry Deletion Audit:** We formalize in Lean 4.36.0 the concatenation step of Gu, Zhou, Wang, & Fan (`arXiv:2004.05351`, Theorem 1), the `4m + 3` gap-2 doubling and `4m + 5` single-defect extension bridges on classical Turyn sequences `TS(13)` and `TS(15)`, the `N = 5` split-forcing theorem, the `not IsSymConcat` exclusion for the `4k +/- 1` midpoint insertion/deletion pairs (Liu, Parampalli, & Guan 2014), and three endpoint impossibility theorems for literal 3-entry deletions. Exhaustive enumeration gives the exact canonical optimal class counts `(concat, non-concat)` for `N = 3..15`, showing non-concatenation classes become the majority at `N = 13` (`45/88`) and `N = 15` (`89/175`). A deduplicated computational audit of literal 3-entry deletions across `678.1B` distinct per-source pairs (`L >= 40`) yields `0` optimal hits at `L = 40, 52, 64, 80` (complete Borwein-Ferguson census) and tested structured families at `L = 100, 104`; this audits literal deletion only and does not refute the paywalled paper of Chen & Li (SPIE 2023).
4. **Supporting Results on Open Periodic Golay Pairs (`170, 178, 218`):** In a dedicated supporting section (Section 4) and companion note (`paper/MULTIPLIERS.md`), we document the updated periodic Golay pair literature frontier (`< 300`, as of 2026-12-30) and ordinary common multiplier exclusions via classical Gaussian-cyclotomic divisibility, crediting prior odd-order exclusions in `vatskishan03/Hadamard` (`178, 218, 274, 298`) and Yi Yu (`DOI: 10.5281/zenodo.24801761`) for symmetric compression exclusion at `v = 106`.

---

## 1. Visual Overview

![Optimal Odd-Length Type-II Binary ZCP Landscape N = 3..115](../figures/fig1_obzcp_coverage_landscape.png)

![Exact Autocorrelation Profiles of All 7 New Open Lengths, Non-Concatenation Census and KLT Q4.6 Pairs](../figures/fig2_autocorrelation_and_nonconcat.png)

---

## 2. Definitions, Template Audit, and Verified Witness Tables

### 2.1 Definitions and Concatenation Credit

Let `N = 2m + 1` be odd (`m >= 1`) and `A, B in {-1, +1}^N`. The aperiodic autocorrelation function (AACF) at shift `u in {0, 1, ..., N - 1}` is:

```text
R_A(u) = sum_{i=0}^{N-1-u} A_i A_{i+u},    C(u) = R_A(u) + R_B(u).
```

Following Gu, Zhou, Wang, & Fan (*IEEE Trans. Inf. Theory* 67(6):3497-3508, 2021; `arXiv:2004.05351`, Lemmas 1-2 and Definitions 6-7):

- **Z-optimal Type-II OB-ZCP:** Achieves the maximum Type-II zero-correlation zone (ZCZ) width `Z = (N + 1) / 2 = m + 1`, meaning `C(u) = 0` for all `u in {m + 1, ..., 2m}`. Out-of-zone sidelobes `|C(u)|` for `1 <= u <= m` may exceed 2 (commonly 2 or 6).
- **Optimal Type-II OB-ZCP (Definition 7):** A Z-optimal Type-II OB-ZCP that additionally attains the Lemma 2(2) lower bound with equality at every out-of-zone lag: `|C(u)| = 2` for all `u in {1, ..., m}`.
- **Concatenation Step (Gu et al., `arXiv:2004.05351`, Theorem 1):** Given any uneven-length binary pair `(x, y)` of lengths `(m, m + 1)`, setting `A = x || y` and `B = x || (-y)` cancels all cross-boundary correlations, yielding `C(u) = 0` for `m + 1 <= u <= 2m` and `C(u) = 2(R_x(u) + R_y(u))` for `1 <= u <= m`. As also noted in `2022EAL2071` (Table 2), the resulting pair is optimal whenever `(x, y)` is an uneven almost-complementary pair (`|R_x(u) + R_y(u)| = 1` for all `1 <= u <= m`, i.e., Katz-Lee-Trunov Question 4.4, `arXiv:1711.02233`, *IEEE Trans. Inf. Theory* 66(12):7728-7738, 2020).

### 2.2 Full Template Coverage Check & Disclosure at `N = 67` and `N = 71`

Let `G = 2^a 10^b 26^c` denote a binary Golay length (`a, b, c >= 0`). Every one of the seven newly constructed odd lengths (`N = 67, 69, 73, 95, 97, 111, 113`) was checked against **all** published odd-length Type-II OB-ZCP templates identified in our literature survey (checked 2026-12-30; see `data/sources.md`):

- **Published optimal templates:** `2G - 1`, `2G + 1` (Gu et al., `arXiv:2004.05351`, Theorems 5-6; Katz-Lee-Trunov, `arXiv:1711.02233`, Proposition 4.5), and `G - 1`, `G + 1` (when `G` is even, already a subset of `2G' +/- 1` except at non-doubled Golay lengths such as `G = 10, 26, 100`, where `10^b + 1` is non-Z-optimal per Adhikary et al. `arXiv:1909.10204`).
- **Published Z-optimal / mixed templates:** `2^a 10^b 26^c - 3` (`a >= 1`, `a + b + c >= 2`; Chen & Li, *Proc. SPIE 12970*, 129701U, 2023, `DOI: 10.1117/12.3012111`), `2^m + 3` (Shen et al., *IEEE SPL* 26(12), 2019, `DOI: 10.1109/LSP.2019.2954805`), `2^a 10^b 26^c + 3` (`a >= 1`; Tian, Yang, & Wang, *IEICE Trans. Fundamentals*, Apr 2021, `DOI: 10.1587/transfun.2020EAL2069`; Lin et al., *JEIT*, 2023, `DOI: 10.11999/JEIT220014`), `2G + 3` (`2022EAL2071`, `DOI: 10.1587/transfun.2022EAL2071`), and `2^m + 7` (Sun, *Advances in Applied Mathematics*, Oct 2026, `DOI: 10.12677/aam.2026.1510399`).

Template-by-template disposition of the seven newly constructed lengths:

- **`N = 67` (`64 + 3 = 2*32 + 3`):** **Z-optimal vs. optimal disclosure.** Four earlier publications cover `N = 67` with **Z-optimal** (non-optimal, out-of-zone sidelobes 2 or 6) constructions: Shen et al. (2019, `2^m + 3`, titled "New Optimal" in the Z-optimal sense), Tian, Yang, & Wang (2021, `2020EAL2069`, `2^a 10^b 26^c + 3`), Lin et al. (2023, `JEIT220014`, `2^a 10^b 26^c + 3`), and `2022EAL2071` (`2G + 3`). None claims or achieves full optimality (`|C(u)| = 2` for all `1 <= u <= 33`). What is newly established here at `N = 67` is an **optimal** Type-II OB-ZCP.
- **`N = 69, 73, 95, 113`:** Strictly outside every listed template (`2G +/- 1`, `G +/- 1`, `G - 3`, `G + 3`, `2G + 3`, `2^m + 3`, `2^m + 7`).
- **`N = 97` (`100 - 3`):** Outside `2^a 10^b 26^c - 3` (`a >= 1`) because `100 = 10^2` has `a = 0` (`50` is not a Golay number); in addition, our literal 3-entry deletion audit over `256` structured `10 x 10` product Golay pairs at `L = 100` yielded `0` optimal hits.
- **`N = 111` (`104 + 7`):** Outside `2^m + 7` (which applies to powers of two only and produces Z-optimal pairs only) and outside every other listed template.
- **Unresolved length `N = 71` (`64 + 7`):** Covered as **Z-optimal only** (zone width `2^(m-1) + 4 = 36`, not optimal) by Sun (2026, `DOI: 10.12677/aam.2026.1510399`); full optimality at `N = 71` remains open. Note also that Sun (2026) attributes optimal Type-II pairs at `10^b + 1` to Adhikary et al., whereas the primary source (`arXiv:1909.10204`) gives zone width `41` (not `51`) at `N = 101`, so `N = 101` remains unresolved for full optimality.

### 2.3 Master Coverage Table (`N = 55..113`)

Every odd pair `(A, B)` below is constructed from an uneven seed `(x, y)` of lengths `(m, m + 1)` via Gu et al. Theorem 1 (`A = x || y`, `B = x || (-y)`), where `+` denotes `+1` and `-` denotes `-1`. The master file `data/all_witnesses_3_to_113.jsonl` contains all **43 verified odd lengths** (`N = 3..69` continuous, plus `73, 79, 81, 95, 97, 103, 105, 111, 113`); the 13 unresolved odd lengths `<= 113` are `71, 75, 77, 83, 85, 87, 89, 91, 93, 99, 101, 107, 109`.

The witnesses at `N = 55, 57, 59, 61` originated in an earlier unpublished stage of this same project and are consolidated, certified in Lean 4.36.0, and published here for the first time alongside the seven newly constructed lengths `N = 67, 69, 73, 95, 97, 111, 113`.

| Length `N` | Seed `m` | Width `Z` | Status vs Checked Sources (2026-12-30) | Construction / Provenance | Lean 4.36.0 Evidence |
|---:|---:|---:|---|---|---|
| 55 | 27 | 28 | Outside all listed templates (earlier stage, first published here) | Direct search (earlier stage) | `obzcp55_valid` |
| 57 | 28 | 29 | Outside all listed templates (earlier stage, first published here) | Direct search (earlier stage) | `obzcp57_valid` |
| 59 | 29 | 30 | Outside all listed templates (earlier stage, first published here) | Direct search (earlier stage) | `obzcp59_valid` |
| 61 | 30 | 31 | Chen-Li flagged (`64 - 3`); literal 3-del: 0 optimal (B-F); earlier stage | Direct search (earlier stage) | `obzcp61_valid` |
| 63, 65 | 31, 32 | 32, 33 | Known (`2*32 +/- 1`, Gu et al. / KLT) | Golay neighbor | `golay_obzcp_left/right` |
| **67** | **33** | **34** | **NEW optimal** (prior Z-optimal only: Shen 2019, Tian 2021, Lin 2023, `2022EAL2071`) | Spectral half-word matching | **`obzcp67_valid`** |
| **69** | **34** | **35** | **NEW optimal** (outside all listed templates; extends continuous run to `3..69`) | Spectral half-word matching | **`obzcp69_valid`** |
| 71 | 35 | 36 | Unresolved for optimality (Sun 2026 Z-optimal at `2^6 + 7`; `M = 36` mag-2 1/2-defect excl.) | Bounded direct passes | -- |
| **73** | **36** | **37** | **NEW optimal** (outside all listed templates) | Spectral half-word matching | **`obzcp73_valid`** |
| 75, 77 | 37, 38 | 38, 39 | Unresolved (`77` Chen-Li flagged; literal 3-del 0 opt B-F; `M = 38` mag-2 1-def excl.) | Bounded direct passes | -- |
| 79, 81 | 39, 40 | 40, 41 | Known (`2*40 +/- 1`, Gu et al. / KLT) | Golay neighbor | `golay_obzcp_left/right` |
| 83..93 | 41..46 | 42..47 | Unresolved (`83` direct probe; gap-2 `m = 20..22` excl.) | Bounded / gap-2 sieve | -- |
| **95** | **47** | **48** | **NEW optimal** (outside all listed templates) | `gap2_doubling` (`TS(13)`) | **`obzcp95_valid`** |
| **97** | **48** | **49** | **NEW optimal** (outside all listed templates; `100` `10x10` 3-del 0 opt) | `single_defect_extension` (`M = 48`) | **`obzcp97_valid`** |
| 99, 101 | 49, 50 | 50, 51 | Unresolved (`99` gap-2 excl.; `101` Chen-Li flagged, prod/H-reg 3-del 0 opt) | Gap-2 / deletion sieve | -- |
| 103, 105 | 51, 52 | 52, 53 | Known (`2*52 +/- 1`, Gu et al. / KLT) | Golay neighbor | `golay_obzcp_left/right` |
| 107, 109 | 53, 54 | 54, 55 | Unresolved (`107` gap-2 `m = 26` excluded) | Gap-2 sieve | -- |
| **111** | **55** | **56** | **NEW optimal** (outside all listed templates) | `gap2_doubling` (`TS(15)`) | **`obzcp111_valid`** |
| **113** | **56** | **57** | **NEW optimal** (outside all listed templates) | `single_defect_extension` (`M = 56`) | **`obzcp113_valid`** |

### 2.4 Exact Verified Seeds for All 7 Newly Constructed Lengths (`data/new_7_open_seeds.jsonl`)

```text
N=67  (m=33):
  x = +++-+-+--+++++++--++++--+--+---+-
  y = ++-+++-++---+--+-++-++++---+++-+-+

N=69  (m=34):
  x = ++--+++++-++--++++++---+-+--+-++-+
  y = ++++--+++++--+----+--+++-+-+-+-+--+

N=73  (m=36):
  x = ++--++++++---++-+++++-+-+-+-+--+-++-
  y = +--+-++++-----+---++-++-+++-++++--++-

N=95  (m=47, from gap-2 m=23 / TS(13)):
  x = +++++----++--++-+--+-+-+-+-+-++--+--+++--++++++
  y = +++++----++--++-+--+-+--+-+-+--++-++---++-------

N=97  (m=48, from single-defect M=48 / TS(13)):
  x = +++++----++--++-+--+-+-+-+-+-++--+--+++--+++++++
  y = +++++----++--++-+--+-+--+-+-+--++-++---++--------

N=111 (m=55, from gap-2 m=27 / TS(15)):
  x = +++++-++-+--+---++++---+-+-+++---+-+-++--++--++++++-++-
  y = +++++-++-+--+---++++---+-+----+++-+-+--++--++------+--+-

N=113 (m=56, from single-defect M=56 / TS(15)):
  x = +++++-++-+--+---++++---+-+-+++---+-+-++--++--++++++-++-+
  y = +++++-++-+--+---++++---+-+----+++-+-+--++--++------+--+-+
```

### 2.5 Equal-Length Even Almost-Complementary Pairs (Katz-Lee-Trunov Question 4.6)

Katz, Lee, & Trunov (`arXiv:1711.02233`, Question 4.6) ask for which even `M > 0` there exists an equal-length binary pair `(P, Q)` of length `M` whose AACF sum vanishes at every lag `1 <= u < M` except the midpoint `d = M / 2`, where `C(M / 2) in {-2, +2}`. KLT reported existence at `M in {6, 12, 24}` alongside examples at `M in {2, 4}`, noted that their search reached `M = 26` and did not settle lengths where a Golay pair exists (such as `8, 16, 20`), and reported nonexistence at `14, 18, 22`.

Applying the gap-2 bridge `P = x || y`, `Q = x || (-y)` (`M = 2m + 2`, `d = m + 1`) to classical skew-symmetric gap-2 / Turyn sequence inputs `m in {3, 5, 7, 9, 11, 13, 23, 27}` (corresponding to `TS(n + 1)` for `n + 1 in {3, 4, 5, 6, 7, 8, 13, 15}`) produces valid KLT Question 4.6 pairs across **`M in {8, 12, 16, 20, 24, 28, 48, 56}`**:

- Already reported by KLT: `M = 12, 24` (explained uniformly by the bridge).
- Within KLT's `M <= 26` search range at Golay lengths (unsettled in KLT; small cases also accessible by direct search): `M = 8, 16, 20`.
- **Extending KLT's reported set beyond `M = 26`:** **`M = 28`** (from `m = 13`, `TS(8)`), **`M = 48`** (from `m = 23`, `TS(13)`), and **`M = 56`** (from `m = 27`, `TS(15)`).

All eight bridge lengths (`M = 8, 12, 16, 20, 24, 28, 48, 56`) are verified by `verification/verify_all.py`, and `M = 48, 56` are stored in `data/even_acp_48_56.jsonl` and machine-certified in Lean 4.36.0 (`even_acp48_valid`, `even_acp56_valid`):

```text
M=28 (from TS(8) / gap-2 m=13; single defect at d=14, value -2):
  P = +-----++-+-++----+--++---+-+
  Q = +-----++-+-++++++-++--+++-+-

M=48 (from TS(13) / gap-2 m=23; single defect at d=24, value +2; Lean: even_acp48_valid):
  P = +++++----++--++-+--+-+-+-+-+-++--+--+++--+++++++
  Q = +++++----++--++-+--+-+--+-+-+--++-++---++-------

M=56 (from TS(15) / gap-2 m=27; single defect at d=28, value +2; Lean: even_acp56_valid):
  P = +++++-++-+--+---++++---+-+-+++---+-+-++--++--++++++-++-+
  Q = +++++-++-+--+---++++---+-+----+++-+-+--++--++------+--+-
```

---

## 3. Algebraic Bridges, Non-Concatenation Classification, and Literal Deletion Audit

### 3.1 Gap-2 Doubling (`4m + 3`), Single-Defect Extension (`4m + 5`), and Classical Turyn Inputs

The two bridges below are short, elementary algebraic lemmas on classical inputs, formalized in `lean/ZcpTheorems.lean`:

- **Theorem 3.1 (`Zcp.gap2_doubling`, `Zcp.gap2_obzcp_4m_plus_3`):** Let `(x, y) in {-1, +1}^m x {-1, +1}^{m+2}` (`m >= 1`) satisfy `R_x(u) + R_y(u) = 0` for all `1 <= u <= m`. Setting `y' = y[:-1]` (length `m + 1`), `(x || y', x || (-y))` is an uneven almost-complementary pair of lengths `(2m + 1, 2m + 2)`, yielding an optimal Type-II OB-ZCP of length `4m + 3` (`Z = 2m + 2`) via Gu et al. Theorem 1.
- **Theorem 3.2 (`Zcp.single_defect_extension`, `Zcp.gap2_to_single_defect_even_acp`, `Zcp.gap2_obzcp_4m_plus_5`):** Let `(P, Q) in {-1, +1}^M x {-1, +1}^M` (even `M >= 2`) satisfy `R_P(u) + R_Q(u) = 0` for all `1 <= u < M` except a single lag `d` (`1 <= d < M`) where `R_P(d) + R_Q(d) = 2e` (`e in {-1, +1}`). Setting `s = -e Q[M - d]`, `(P, Q || [s])` is an uneven almost-complementary pair of lengths `(M, M + 1)` yielding an optimal Type-II OB-ZCP of length `2M + 1`. Applying this to `P = x || y`, `Q = x || (-y)` (`M = 2m + 2`, `d = m + 1`, `e = y[0] y[m + 1]`) yields length `4m + 5` (`Z = 2m + 3`).
- **Classical Turyn Sequence Origin:** Turyn sequences `TS(t)` (lengths `(t, t, t - 1, t - 1)` with zero nonperiodic autocorrelation sum) were constructed by Turyn; known orders are `t in {2..8, 13, 15}` (as reported in `arXiv:2306.16812`, Section 4.1), and exhaustive enumeration below `t = 43` was carried out by Edmondson, Seberry, & Anderson (*Math. Comp.* 62(205):351-362, 1994, `DOI: 10.1090/S0025-5718-1994-1203733-8`, Def. 7). For `n >= 2`, skew-symmetric gap-2 pairs `(x, y)` of odd lengths `(2n - 1, 2n + 1)` correspond bijectively to unnormalized quadruples `(A, B, C, D) = (y_even, [+1] || x_odd || [-(-1)^n], x_even, y_odd)` with the Turyn reflection symmetries, fixed `B` endpoints (`B[0] = +1, B[n] = -(-1)^n`), and zero total autocorrelation sum on `1..n`. Writing `V` for the interior of `B`, the lag `n - 1` equation `2(-1)^n (A[0] A[1] - 1) = 0` forces `A[0] = A[1]`, and independently negating `A, V, C, D` as needed to start positive while keeping the fixed `B` endpoints recovers `TS(n + 1)` in Edmondson-Seberry-Anderson Def. 7 normal form (verified across all 144 skew gap-2 pairs for `n = 2..7`; `n = 1` uses the separate short convention `(+-, ++, +, +)`). Thus classical `TS(13)` and `TS(15)` are the exact inputs behind `M = 48, 56` and `N = 95, 97, 111, 113`.
- **Exhaustive Integer-Sieve Exclusions:**
  - Unrestricted gap-2 pairs `(m, m + 2)` for `1 <= m <= 28` exist if and only if `m in {1, 2, 3, 5, 7, 9, 11, 13, 23, 27}` (excluding `18..22, 24..26, 28`).
  - Skew-symmetric gap-2 pairs for odd `1 <= m <= 55` exist if and only if `m in {1, 3, 5, 7, 9, 11, 13, 23, 27}` (matching known Turyn orders `t = n + 1 in {2..8, 13, 15}`).
  - Magnitude-2 single-defect even ACPs at `M = 36, 38` (`183,450` and `787,621` retained words) and magnitude-2 two-defect even ACPs at `M = 36` (`2,520,749` retained words) returned `0` hits.

### 3.2 Non-Concatenation Classification (`N = 3..15`) and Orbit Exclusion

- **Universal Anti-Symmetry Law (`Zcp.zopt_antisymmetry`):** Every Z-optimal Type-II OB-ZCP `(A, B)` of odd length `2m + 1` satisfies `A[k] A[2m - k] + B[k] B[2m - k] = 0` for all `0 <= k < m`.
- **`N = 5` Split Forcing (`Zcp.n5_zopt_is_sym_concat`):** Every Z-optimal Type-II OB-ZCP of length `N = 5` (including every optimal pair) satisfies `IsSymConcat` (concatenation-equivalent under the full 64-element AACF symmetry group allowing either split position).
- **Exhaustive Census (`N = 3..15`, reproducible via `verification/verify_nonconcat_census.py`):** Canonical optimal AACF equivalence classes split as `(concat, non-concat)`:
  - `N = 3`: `(1, 0)` (total `1`)
  - `N = 5`: `(3, 0)` (total `3`)
  - `N = 7`: `(7, 2)` (total `9`)
  - `N = 9`: `(18, 10)` (total `28`)
  - `N = 11`: `(21, 17)` (total `38`)
  - `N = 13`: `(43, 45)` (total `88`)
  - `N = 15`: `(86, 89)` (total `175`)
  Across all optimal pairs at `N = 3..15`, Lean's predicate `IsSymConcat(A, B, m)` matches membership in the full 64-element AACF concatenation orbit with `0` mismatches.
- **Orbit Exclusion (`Zcp.nonconcat_4k_plus_1_not_sym_concat`, `Zcp.nonconcat_4k_minus_1_not_sym_concat`):** For every Golay pair `(a, b)` of length `k >= 2`, the midpoint insertion/deletion pairs at lengths `4k +/- 1` (which reduce on the GDJ subclass to **Liu, Parampalli, & Guan**, *IEEE Trans. Inf. Theory* 60(11), 2014, `DOI: 10.1109/TIT.2014.2335731`, Theorem 5, Table III, cases 5 and 8, and relate to **Zeng et al.**, *IEEE Commun. Lett.* 24:1163-1167, 2020) are formally proved in Lean 4 to be optimal and to satisfy `not IsSymConcat`.

### 3.3 Computational Audit of Literal 3-Entry Deletions (Chen & Li, SPIE 2023)

Junjie Chen & Xudong Li (*"New construction of Z-optimal type-II binary Z-complementary pairs of odd length"*, *Proc. SPIE 12970*, SPCS 2023, 129701U, 21 Dec 2023, `DOI: 10.1117/12.3012111`) construct Type-II OB-ZCPs of lengths `2^a 10^b 26^c - 3` (`a >= 1`, `a + b + c >= 2`) via Turyn's construction and a deletion function. The indexed Semantic Scholar abstract states that the construction yields `"not only Z-optimal ... but also optimal ones"`, without specifying which lengths in the family are optimal. Because the SPIE full text is closed access and was not inspected, our results below strictly audit the **literal 3-entry deletion model** on binary Golay pairs and **do not refute the paywalled paper** (in particular, our finding of `16` optimal hits at `L = 32, N = 29` is consistent with the abstract, and `N = 61, 77, 101` retain a conservative bibliographic caveat).

- **Lean-Certified Conditional Endpoint Bounds (`ZcpTheorems.lean`, `ZcpObstructions.lean`):** For an inner Golay pair `(a, b)` of length `G >= 3` (`L = 2G`), deleting the first 2 bits of `a` and first 1 bit of `b` and concatenating gives `C(u) in {-6, -2, +2, +6}` for `1 <= u <= G - 2` and `0` for `u >= G - 1` (`Zcp.chen_li_endpoint_3term_formula`, `Zcp.chen_li_endpoint_zopt_and_bound`). Three orientation-specific Lean theorems rule out optimality (`|C(u)| = 2`) for inner `G = 2M`:
  - **Theorem A (`chen_li_impossibility_A`):** Same-end 2+1 deletion on concatenated `(c || d, c || (-d))` for `M >= 6`.
  - **Theorem B (`chen_li_impossibility_B`):** Split-end deletion (`a[1:-1]`, `b[1:]`) on concatenated `(c || d, c || (-d))` for even `M >= 4`.
  - **Theorem C (`chen_li_impossibility_C`):** Same-end 2+1 deletion on interleaved `(interleave c d, interleave c (-d))` for even `M >= 4`.
  These three theorems do not cover opposite-end cuts, split-end interleaved cuts, or general Turyn products.
- **Deduplicated Literal 3-Entry Deletion Census:**

| Source `L` | Scope | Golay Reps | Raw Visits | Distinct Pairs (Per Source) | Distinct Z-opt | Distinct Optimal |
|---:|---|---:|---:|---:|---:|---:|
| 32 (`N = 29`) | Complete Borwein-Ferguson | 480 | 264,208,136 | 191,131,464 | 141,579 | **16** (34 visits) |
| 40 (`N = 37`) | Complete Borwein-Ferguson | 304 | 618,707,203 | 473,463,424 | 182,402 | **0** |
| 52 (`N = 49`) | Complete Borwein-Ferguson | 16 | 153,137,565 | 123,895,120 | 24,406 | **0** |
| 64 (`N = 61`) | Complete Borwein-Ferguson | 5,760 | 187,350,538,336 | 157,280,075,904 | 9,370,975 | **0** |
| 80 (`N = 77`) | Complete Borwein-Ferguson | 3,216 | 392,741,856,672 | 340,715,790,684 | 11,297,926 | **0** |
| 100 (`N = 97`) | Restricted (`10 x 10` products) | 256 | 117,739,565,336 | 104,956,449,392 | 96,656 | **0** |
| 104 (`N = 101`) | Restricted (product + H-reg) | 144 | 83,307,609,024 | 74,583,697,036 | 1,298,732 | **0** |

Total across tested `L >= 40`: **678,133,371,560 distinct per-source pairs** (`781,911,414,136` raw visits), **0 optimal hits**. Borwein & Ferguson (*Math. Comp.* 72(242):984, 2003) covers all binary Golay pairs through `L = 82`; `L = 100` and `L = 104` cover restricted structured families only.

---

## 4. Supporting Results: Open Periodic Golay Pairs (`< 300`) and Ordinary Multiplier Restrictions

This supporting section summarizes the updated periodic Golay pair (PGP) literature status below order 300 and companion ordinary common multiplier restrictions proved in full in `paper/MULTIPLIERS.md`.

### 4.1 Updated PGP Literature Frontier (`< 300`, as of 2026-12-30)

Starting from the 16 historically open PGP orders `<= 300` listed in Dokovic & Kotsireas (`arXiv:1310.5773`, Section 5), subsequent explicit constructions cover:

- `90`: Lumsden, Kotsireas, & Bright (`arXiv:2408.15611`, 2024/2025).
- `106`: Wu & Peng (Hexagon `2611.01342v1`, Nov 2026) and Germanov (`artemg/periodic-golay-106-130`, Hexagon `2612.04083v1`). **Bibliographic note:** Dokovic, Kotsireas, Kumar, O Cathain, & Seberry (`arXiv:2612.12658`, 2026-12-08, Table 3) still lists length `106` as open, whereas the published length-106 pair is directly verified to have zero periodic autocorrelation sum at every nonzero shift.
- `130`: Germanov (`artemg/periodic-golay-106-130`, Hexagon `2612.04083v1`) and Wu & Peng (`arXiv:2612.04384`, Theorem 5.1).
- `146` and `194`: K. Kumar (`vatskishan03/Hadamard`, last pushed 2026-11-06; `arXiv:2612.12658`, Dec 2026).
- Exact PGP doubling `v -> 2v` (conditional implication certified in Lean `Zcp.pgp_doubling`) covers `148 = 2*74` (known prior to 2013), `180 = 2*90`, `212 = 2*106`, and `292 = 2*146`.

This leaves **`170, 178, 218, 234, 250, 274, 290, 298`** unresolved on the historical list as of 2026-12-30.

### 4.2 Ordinary Common Multiplier Exclusions (Supporting Analysis)

Using classical Gaussian-cyclotomic divisibility in `Z[i][X] / (Phi_p(X))` and discrete Parseval (in the methodological tradition of Turyn 1965, Lander 1983, Ma 1985, and Arasu & Xiang 1992), `paper/MULTIPLIERS.md` establishes necessary restrictions on ordinary common multipliers `g in (Z/vZ)^x` fixing each word independently up to arbitrary affine shift `W(g j + s) = W(j)` (with no sign twist or word swap). For fixed-center shifts (`gcd(g - 1, v) | s`) the proof reduces directly to `W(g j) = W(j)`. Moreover, **any non-center shift `s`** (`gcd(g - 1, v) \nmid s`, such as odd `s` with odd half-order `r`, or `17 \nmid s` at `v = 170` for `g in {103, 137}`) forces either `Alt(W) = 0` (impossible because `2v in {340, 356, 436, 4p}` is never a square) or `(v / q)`-periodicity for an odd prime divisor `q | v` (impossible because `P_A(v / q) + P_B(v / q) = 0` cannot hold when `P_W(v / q) = +v` and `q` is odd).

- **Prior odd-order exclusions (`vatskishan03/Hadamard`, last pushed 2026-11-06):** Already excludes order `11` at `v = 178`, orders `9` and `27` at `v = 218`, order `17` at `v = 274`, and order `37` at `v = 298`.
- **Combined ordinary-multiplier survival sets:**
  - `v = 170`: `{1, 69}` only (even orders mod `17` and order-4 mod `5` excluded; exact length-34 cross-projection also eliminates `g = 21`; bounded `g = 69` tabu lift reached full energy `1,728`).
  - `v = 178`: `{1}` only (even orders excluded here; odd order `11` previously excluded in `vatskishan03/Hadamard`).
  - `v = 218`: `{1, 45, 63}` (order-3 subgroup) only (even orders excluded here; orders `9` and `27` previously excluded in `vatskishan03/Hadamard`).
- **Symmetric PGP Corollary & Prior-Art Disclosures:** The `h = 1` argument excludes symmetric PGPs (`W(-j) = W(j)`) at `v = 2p` for every prime `p = 1 (mod 4)` with `p >= 13` (and brute force confirms `p = 5`, `v = 10`). At `p = 53` (`v = 106`), this is already implied by Yi Yu (`DOI: 10.5281/zenodo.24801761`, 2026-12-03), who proves a stronger obstruction excluding both length-106 compressions from being symmetric; no priority is claimed at `p = 53`. In addition, Balonin & Dokovic (2015, *"Symmetry of two-circulant Hadamard matrices and periodic Golay pairs"*, `DOI: 10.15217/issn1684-8853.2015.3.16`) was not inspected in full and remains an open bibliographic check for earlier symmetric PGP exclusions.

---

## 5. Pure Init-Only Lean 4.36.0 Formalization (`lean/`)

All formal proofs live in `lean/` (`lean-toolchain`: `leanprover/lean4:v4.36.0`) and build from scratch with zero Mathlib and zero external dependencies via `lake build` or `bash build.sh`:

| Module | Public Theorems | Private Theorems | Scope |
|---|---:|---:|---|
| `ZcpCore.lean` | 67 | 0 | Exact integer `aacf`, `pacf`, `sumRange` equivalences, `IsOptimalTypeIIOBZCP`, `IsSingleDefectEvenACP` (even `M >= 2`), `IsPeriodicGolayPair` (even `v >= 2`) |
| `ZcpTheorems.lean` | 22 | 7 | `concat_optimal_typeII_obzcp` (Gu et al. Thm 1), `golay_obzcp_left/right`, `pgp_doubling`, `gap2_doubling`, `gap2_obzcp_4m_plus_3`, `single_defect_extension`, `gap2_to_single_defect_even_acp`, `gap2_obzcp_4m_plus_5`, `nonconcat_golay_4k_plus_1/minus_1`, `nonconcat_4k_plus_1/minus_1_not_sym_concat`, `zopt_antisymmetry`, `chen_li_endpoint_3term_formula/zopt_and_bound` |
| `ZcpObstructions.lean` | 15 | 3 | `polyEval_sq_eq`, `golay_polyEval_sq_le`, `chen_li_impossibility_A`, `chen_li_impossibility_B`, `chen_li_impossibility_C`, `n5_zopt_is_sym_concat` |
| `ZcpWitnesses.lean` | 33 | 0 | Sound Bool checkers + kernel `decide` + universal theorem composition (explicit lengths): `obzcp55_valid`..`obzcp61_valid`, `obzcp67_valid`, `obzcp69_valid`, `obzcp73_valid`, `obzcp95_valid`, `obzcp97_valid`, `obzcp111_valid`, `obzcp113_valid`, `even_acp48_valid`, `even_acp56_valid`, `nonconcat_N7/N9/N15/N17_certified` |
| **Total** | **137** | **10** | **0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 137/137 standard axioms only (`Classical.choice`, `Quot.sound`, `propext`)** |

---

## 6. Open Boundaries and Limitations

- **No new infinite family of optimal Type-II OB-ZCPs strictly outside `2G +/- 1` lengths** is established here. Turyn sequences `TS(t)` are presently known only for `t in {2..8, 13, 15}` (enumerated below `43` by Edmondson, Seberry, & Anderson 1994), and direct Golay Kronecker multiplication scales nonzero residuals by `k >= 2` (though this does not rule out general base-sequence, T-sequence, or Boolean constructions).
- **Thirteen odd lengths `<= 113` remain open for full optimality:** `71, 75, 77, 83, 85, 87, 89, 91, 93, 99, 101, 107, 109` (with `71` covered as Z-optimal by Sun 2026 and `77, 101` retaining the Chen & Li SPIE 2023 bibliographic caveat). Bounded direct spectral passes (`26.31B` screened word visits across 10 passes on `71, 75, 77, 83`) do not establish nonexistence.
- **Unrestricted PGP existence at `170, 178, 218`** remains open.
