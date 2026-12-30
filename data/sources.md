# Prior-Art Bibliography and Literature Census (Checked 2026-12-30)

This file records the verified bibliography, template checks, and bibliographic disclosures supporting `paper/MANUSCRIPT.md` and `paper/MULTIPLIERS.md`. All priority statements are relative to the sources checked as of 2026-12-30.

---

## 1. Core Type-II OB-ZCP and Almost-Complementary Pair References

1. **Gu, Zhou, Wang, & Fan (2021)**
   - *"New Results on Optimal Binary Z-Complementary Pairs"*, *IEEE Trans. Inf. Theory* 67(6):3497-3508, 2021 (`arXiv:2004.05351`, `DOI: 10.1109/TIT.2020.3007670`).
   - Defines Z-optimal and optimal Type-II OB-ZCPs (Definitions 6-7, Lemmas 1-2), proves the concatenation construction `A = x || y, B = x || (-y)` (Theorem 1), establishes optimal Type-II OB-ZCPs at `2G +/- 1` (Theorems 5-6), and reports optimal odd-length coverage through `N <= 53` (Remark 8).
2. **Katz, Lee, & Trunov (2020)**
   - *"Crosscorrelation of Golay Sequences and Almost-Complementary Pairs"*, *IEEE Trans. Inf. Theory* 66(12):7728-7738, 2020 (`arXiv:1711.02233`, `DOI: 10.1109/TIT.2020.3011853`).
   - Formulates Question 4.4 (uneven almost-complementary pairs `(m, m + 1)`, verified through `m <= 25`, Proposition 4.5 for Golay lengths) and Question 4.6 (equal-length even almost-complementary pairs, reporting existence at `M in {6, 12, 24}`, examples at `{2, 4}`, nonexistence at `{14, 18, 22}`, and search ceiling `M = 26` leaving Golay lengths unsettled).
3. **Liu, Parampalli, & Guan (2014)**
   - *"Optimal Odd-Length Binary Z-Complementary Pairs"*, *IEEE Trans. Inf. Theory* 60(11):7075-7084, 2014 (`DOI: 10.1109/TIT.2014.2335731`).
   - Theorem 5, Table III (cases 5 and 8) constructs midpoint insertion/deletion pairs at `4k +/- 1` on GDJ Golay pairs; our Lean formalization proves `not IsSymConcat` for all Golay inputs of length `k >= 2`.
4. **Zeng et al. (2020)**
   - *IEEE Commun. Lett.* 24:1163-1167, 2020 (ResearchGate record `339637568`). Related non-concatenation Type-II OB-ZCP constructions.
5. **Adhikary et al. (2019)**
   - `arXiv:1909.10204`. Constructs Type-II binary ZCPs at `10^b + 1`, with length-101 zone width `Z = 41` (not Z-optimal `Z = 51`).
6. **Kazakov & Liu (2024)**
   - `arXiv:2402.06081`. Exhaustive Type-I OB-ZCP study through length `49`.

---

## 2. Published Z-Optimal (Non-Optimal) Constructions Covering `N = 67` and `N = 71`

All four papers below construct **Z-optimal** (not optimal; out-of-zone sidelobes 2 or 6) Type-II OB-ZCPs covering `N = 67`, and the fifth covers `N = 71`:

1. **Shen et al. (2019)** -- *IEEE Signal Process. Lett.* 26(12), 2019 (`DOI: 10.1109/LSP.2019.2954805`). Template `2^m + 3` (covers `67 = 64 + 3`, Z-optimal with sidelobes 2 or 6; title uses "Optimal" in the Z-optimal sense).
2. **Tian, Yang, & Wang (2021)** -- *IEICE Trans. Fundamentals*, April 2021 (`DOI: 10.1587/transfun.2020EAL2069`). Template `2^a 10^b 26^c + 3` (`a >= 1`, covers `67 = 64 + 3`, Z-optimal).
3. **Lin et al. (2023)** -- *J. Electronics & Information Technology (JEIT)*, 2023-03-10 (`DOI: 10.11999/JEIT220014`). Template `2^a 10^b 26^c + 3` (covers `67 = 64 + 3`, Z-optimal).
4. **IEICE `2022EAL2071` (2022)** -- *IEICE Trans. Fundamentals* (`DOI: 10.1587/transfun.2022EAL2071`). Template `2G + 3` (covers `67 = 2*32 + 3`, Z-optimal); Table 2 explicitly notes that concatenation `(x || y, x || (-y))` is optimal when the uneven seed sum has magnitude `1`.
5. **Sun (2026)** -- *Advances in Applied Mathematics*, 2026-10-15 (`DOI: 10.12677/aam.2026.1510399`). Template `2^m + 7` (covers `71 = 64 + 7`, zone width `2^(m-1) + 4 = 36`, Z-optimal only). Note: Sun (2026) cites Adhikary et al. for optimal Type-II pairs at `10^b + 1`, which is contradicted by `arXiv:1909.10204` (`Z = 41` at `N = 101`).

---

## 3. Chen & Li (SPIE 2023) Caveat

- **Junjie Chen & Xudong Li (2023)** -- *"New construction of Z-optimal type-II binary Z-complementary pairs of odd length"*, *Proc. SPIE 12970*, SPCS 2023, 129701U (21 Dec 2023, `DOI: 10.1117/12.3012111`).
- **Verified abstract content (Semantic Scholar):** Targets lengths `2^a 10^b 26^c - 3` (`a >= 1`, `a + b + c >= 2`) using Turyn's construction and a deletion function, stating that it obtains `"not only Z-optimal ... but also optimal ones"`, without specifying which lengths are optimal. (Note: any parenthetical gloss about sidelobes `<= 2` is absent from the verified Semantic Scholar abstract and is omitted here.)
- **Scope of our deletion audit:** The SPIE full text is paywalled and was not inspected. Our `678.1B` Borwein-Ferguson literal 3-entry deletion census audits literal 3-entry deletion only (confirming `16` optimal hits at `L = 32, N = 29` and `0` optimal hits at tested `L >= 40`) and **does not refute** Chen & Li (2023). Accordingly, `N = 61, 77, 101` retain a conservative bibliographic caveat.

---

## 4. Turyn Sequences and Binary Golay Pair Censuses

1. **R. J. Turyn** -- Originator of Turyn sequences `TS(t)` of lengths `(t, t, t - 1, t - 1)` with zero nonperiodic autocorrelation sum; known orders are `t in {2..8, 13, 15}` (see also `arXiv:2306.16812`, Section 4.1).
2. **Edmondson, Seberry, & Anderson (1994)** -- *"On the Existence of Turyn Sequences"*, *Math. Comp.* 62(205):351-362, 1994 (`DOI: 10.1090/S0025-5718-1994-1203733-8`). Exhaustive enumeration and normal form (Definition 7) for `t < 43`.
3. **Borwein & Ferguson (2003)** -- *"A Complete Description of Golay Pairs for Lengths up to 100"*, *Math. Comp.* 72(242):979-993, 2003 (p. 984 table of all binary Golay pairs through `L = 82`).

---

## 5. Periodic Golay Pair (PGP) References (Supporting Section)

1. **Dokovic & Kotsireas (2013)** -- `arXiv:1310.5773` (Section 5, historical list of 16 undecided orders `<= 300`: `90, 106, 130, 146, 170, 178, 180, 194, 212, 218, 234, 250, 274, 290, 292, 298`).
2. **Lumsden, Kotsireas, & Bright (2024/2025)** -- `arXiv:2408.15611` (PGP at `v = 90`).
3. **Wu & Peng (2026)** -- Hexagon `2611.01342v1` (PGPs at `v = 106` in Lean 4) and `arXiv:2612.04384` (half-compressions and `v = 130`).
4. **Germanov (2026)** -- `github.com/artemg/periodic-golay-106-130` and Hexagon `2612.04083v1` (directly verified PGPs at `v = 106` and `v = 130`).
5. **Kumar / `vatskishan03/Hadamard` (last pushed 2026-11-06) & Dokovic, Kotsireas, Kumar, O Cathain, & Seberry (2026-12-08)** -- `github.com/vatskishan03/Hadamard` (`search/pgp`) and `arXiv:2612.12658`. Closes `v = 146` and `v = 194`, and reports odd-order multiplier exclusions at `v = 178` (order `11`), `v = 218` (orders `9` and `27`), `v = 274` (order `17`), and `v = 298` (order `37`). Note: `arXiv:2612.12658` Table 3 still lists `v = 106` as open despite the directly verified length-106 pair above.
6. **Yi Yu (2026-12-03)** -- Zenodo `DOI: 10.5281/zenodo.24801761` (and related notes `24807589`, `24811454`). Excludes both length-106 compressions from being symmetric, implying the `p = 53` symmetric PGP exclusion.
7. **Balonin & Dokovic (2015)** -- *"Symmetry of two-circulant Hadamard matrices and periodic Golay pairs"*, `DOI: 10.15217/issn1684-8853.2015.3.16`. **Disclosed bibliographic gap:** not inspected in full.
8. **Classical Cyclotomic Multiplier Theory:** Turyn (1965), Lander (1983), Ma (1985), Arasu & Xiang (*Des. Codes Cryptogr.* 2:257-262, 1992), Schmidt (1999).
