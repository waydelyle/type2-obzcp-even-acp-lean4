# Necessary Restrictions on Ordinary Common Multipliers for Periodic Golay Pairs

## Scope, Context, and Prior Art

An **ordinary common multiplier** `g` of a periodic Golay pair (PGP) `(A, B)` of even length `v` is a unit `g in (Z/vZ)^x` fixing each word independently up to an affine shift:

```text
W(g j + s_W) = W(j)   for all j in Z/vZ,   W in {A, B}.
```

No interchange of words (`A <-> B`) or sign twist (`W -> -W`) is assumed. The algebraic proof below uses classical Gaussian-cyclotomic divisibility in `Z[i][X] / (Phi_p(X))` and discrete Parseval (in the tradition of Turyn 1965, Lander 1983, Ma 1985, and Arasu & Xiang 1992). These restrictions govern existence within the specified multiplier symmetry classes only and do not decide unrestricted PGP existence.

**Prior-Art Credits and Disclosures:**
- **Odd-order exclusions:** The repository `vatskishan03/Hadamard` (`search/pgp`, last pushed 2026-11-06) already reports the odd-order multiplier exclusions at `v = 178` (order `11`) and `v = 218` (orders `9` and `27`), as well as order `17` at `v = 274` and order `37` at `v = 298`. Those odd-order arguments are included below for self-contained completeness and are explicitly credited as prior work.
- **Length-106 bibliographic note:** Dokovic, Kotsireas, Kumar, O Cathain, & Seberry (`arXiv:2612.12658`, 2026-12-08, Table 3) still lists length `106` as open, whereas the published length-106 PGP (Wu & Peng, Hexagon `2611.01342v1`; Germanov, `artemg/periodic-golay-106-130` and `2612.04083v1`) is directly verified to vanish at every nonzero shift.
- **Symmetric PGP disclosures:** For `v = 106` (`p = 53`), the symmetric PGP exclusion below is already implied by Yi Yu (`DOI: 10.5281/zenodo.24801761`, 2026-12-03), who proves a stronger obstruction excluding both compressions at length `106` from being symmetric; no priority is claimed for `p = 53`. Furthermore, Balonin & Dokovic (2015, *"Symmetry of two-circulant Hadamard matrices and periodic Golay pairs"*, `DOI: 10.15217/issn1684-8853.2015.3.16`) was not inspected in full and remains an open bibliographic check for earlier symmetric PGP exclusions.

---

## Theorem Statement

For ordinary common multipliers `g in (Z/vZ)^x` acting independently on each word up to arbitrary affine shift `W(g j + s_W) = W(j)`:

1. At `v = 170`, the only possible multipliers are `g in {1, 69}` modulo `170`.
2. At `v = 178`, only `g = 1` is possible (even orders excluded below; odd order `11` previously excluded in `vatskishan03/Hadamard`).
3. At `v = 218`, only the order-3 subgroup `g in {1, 45, 63}` is possible (even orders excluded below; odd orders `9` and `27` previously excluded in `vatskishan03/Hadamard`).
4. **General Symmetric Corollary:** No symmetric PGP (`W(-j) = W(j)`) exists at `v = 2p` for any prime `p = 1 (mod 4)` with `p >= 13` (and exhaustive search confirms `p = 5`, `v = 10` as well; at `p = 53` this is already implied by Yi Yu, `DOI: 10.5281/zenodo.24801761`).

---

## Step 0: Reduction from Arbitrary Affine Shift to Fixed Center

Consider an arbitrary affine invariance `W(g j + s) = W(j)` on `Z/vZ`.

- If `gcd(g - 1, v) | s`, then `(g - 1) c = -s (mod v)` has a solution `c in Z/vZ`, and translating the word to `W'(j) = W(j + c)` reduces the invariance to the fixed-center equation `W'(g j) = W'(j)` without changing periodic autocorrelation.
- If `gcd(g - 1, v)` does **not** divide `s` (a non-center shift, such as odd `s` with odd half-order `r`, or `17 \nmid s` at `v = 170` with `g in {103, 137}`), then iterating the affine map `T(j) = g j + s` to the order `k = ord_v(g)` produces a nonzero pure translation `T^k(j) = j + t (mod v)` with `t != 0 (mod v)` (or, for odd `s` and odd `r`, an involution sending `j` to `j + v/2` up to reflection, pairing opposite parities). Every such non-center shift forces either `Alt(W) = 0` (impossible because `Alt(A)^2 + Alt(B)^2 = 2v` and `2v in {340, 356, 436, 4p}` is never a perfect square) or `(v / q)`-periodicity of `W` for an odd prime divisor `q | v` (impossible because `P_W(v / q) = +v` forces `P_{W'}(v / q) = -v` for the partner word `W'`, which cannot happen when `q` is odd since a `v`-cycle cannot anti-repeat over an odd quotient `q`).

Hence every surviving ordinary common multiplier up to arbitrary shift reduces to the fixed-center equation `W(g j) = W(j)` for each word independently.

---

## Step 1: Symmetric Compression (`v = 2hp`)

Write `v = 2hp` with `(h, p) = (5, 17)` for `v = 170`, or `h = 1` and prime `p = 1 (mod 4)` (`p >= 13`, including `p = 89` for `v = 178` and `p = 109` for `v = 218`).

Suppose `g` has even order modulo `p`. Then a power `g^r` acts as `-1` modulo `p`, preserves parity modulo `2` (since `g` is odd), and acts as a bijection modulo `h`. Summing each word over positions with fixed parity `e in {0, 1}` and residue `j in Z/pZ` produces compressed entries `a(e, j), b(e, j)` that are odd integers bounded by `h` in absolute value and symmetric in `j`:

```text
a(e, -j) = a(e, j),    b(e, -j) = b(e, j).
```

Because each projected periodic correlation is the sum of the original periodic correlations over its fiber, the sum of the two projected autocorrelations on `C_2 x C_p` equals `4hp = 2v` at `(0, 0)` and `0` elsewhere.

For each sign `t in {+1, -1}`, define `A_j = a(0, j) + t a(1, j)` and `B_j = b(0, j) + t b(1, j)`, form polynomials `A(X), B(X)` with these coefficients, and set `F = A + i B`, `G = A - i B`. Symmetry `A_{-j} = A_j`, `B_{-j} = B_j` implies `A(X^{-1}) = A(X)` and `B(X^{-1}) = B(X)` modulo `X^p - 1`, hence:

```text
F(X) G(X) = 4hp   modulo X^p - 1.
```

Both `F` and `G` have even Gaussian-integer coefficients. At any `p`-th root of unity `z`, `A(z)` and `B(z)` are real, so `|F(z)|^2 = 4hp`.

---

## Step 2: Gaussian-Cyclotomic Divisibility and Parseval Rigidity

Let `k` be a primitive root modulo `p`, and work in the cyclotomic ring `R = Z[i][X] / (Phi_p(X))`, where `Phi_p(X) = 1 + X + ... + X^{p-1}`. In `R`, the product `F(X) G(X^k)` is divisible by `4hp`:

1. **Modulo `4`:** Every coefficient of `F` and `G` lies in `2 Z[i]`, so `F(X) G(X^k) in 4R`.
2. **Modulo `p`:** Since `p = 1 (mod 4)`, `-1` is a square in `F_p`, splitting `F_p[i] ~= F_p x F_p`. In `F_p[X]`, `Phi_p(X) = (X - 1)^{p-1}`, so each component of `R / pR` is the local ring `S = F_p[X] / ((X - 1)^{p-1})`. In each component, `F G = 0` means the `(X - 1)`-adic valuations satisfy `v(F) + v(G) >= p - 1`. Because `k` is a unit modulo `p`, `X^k - 1 = (X - 1)(1 + X + ... + X^{k-1})` where the second factor evaluates to `k != 0 (mod p)` at `X = 1` and is therefore a unit in `S`. Hence `X |-> X^k` preserves the `(X - 1)`-adic valuation of `G` in both components, giving `F(X) G(X^k) = 0` in `R / pR`.
3. **Modulo `h = 5` (for `v = 170, p = 17`):** Since `5 = 1 (mod 4)` (`2^2 = -1 mod 5`), `F_5[i] ~= F_5 x F_5`. Moreover `5^8 = -1 (mod 17)`, so `ord_{17}(5) = 16` and `Phi_{17}(X)` is irreducible over `F_5`. Each component of `R / 5R` is the finite field `F_{5^{16}}`, where `F G = 0` forces `F = 0` or `G = 0`, and `X |-> X^k` is a field automorphism preserving `G = 0`.

Since `4, h, p` are pairwise coprime and `R` is a free `Z`-module, the quotient `U = F(X) G(X^k) / (4hp)` belongs to `R`. At every nontrivial `p`-th root of unity `z`, `U(z) = F(z) / F(z^k)` has modulus `1`. Representing `U` by `p` Gaussian-integer coefficients `u_0, ..., u_{p-1}` (unique up to adding a constant vector), discrete Parseval gives:

```text
sum_{0 <= j < l <= p-1} |u_j - u_l|^2 = p sum_j |u_j|^2 - |sum_j u_j|^2 = p - 1.
```

If two or more entries differ from the majority value, at least `2(p - 2) > p - 1` unordered pairs differ (for `p >= 5`). Hence `p - 1` coefficients are equal and one differs by a Gaussian unit `w in {1, -1, i, -i}`, so `U = w X^r` in `R`. Symmetry `U(X) = U(X^{-1})` forces `r = 0 (mod p)`, so `U = w` and therefore `F(X) = w F(X^k)` in `R`.

Evaluating at `X = 1` modulo `p` yields `(1 - w) F(1) = 0 (mod p)`. If `w != 1`, then `N(1 - w) in {2, 4}` is invertible modulo odd `p`, forcing `p | A(1)` and `p | B(1)`, whence `p^2 | (A(1)^2 + B(1)^2) = 4hp`, impossible. Thus `w = 1` and `F(X) = F(X^k)` in `R`. Reducing exponents modulo `p`, `F(X) - F(X^k)` has zero constant term and is divisible by `Phi_p(X)`, so it vanishes identically. Because `k` is primitive modulo `p`, `A_j` and `B_j` are constant for all `j != 0 (mod p)` for both `t = +1` and `t = -1`. Consequently, each of the four parity rows `a(0, .), a(1, .), b(0, .), b(1, .)` is constant off `j = 0`.

---

## Step 3: Contradictions and Remaining Multipliers

### Case 1: `v = 170` (`h = 5, p = 17`)

- **Even order modulo `17`:** Each parity row sum equals `(DC +/- Alt) / 2` and therefore has magnitude at most `floor(sqrt(340)) = 18`. Since `16 * 3 - 5 = 43 > 18`, the constant off-zero odd entry must have magnitude `1`, capping total compressed energy at `4 * (16 * 1^2 + 5^2) = 164 < 340`, a contradiction.
- **`g = 1 (mod 17)`, order `4` modulo `5` (`g in {103, 137}`):** Each mod-34 fiber splits into one singleton (`0 mod 5`) and one 4-cycle (`{1, 2, 3, 4} mod 5`), forcing every compressed entry to have magnitude `3` or `5`. The compressed energy is at least `4 * 17 * 9 = 612 > 340`, a contradiction.
- This leaves `g = 1 (mod 17)` and `g in {1, -1} (mod 5)`, i.e., **`g in {1, 69}` modulo `170`**.

### Case 2: `v = 2p` for prime `p = 1 (mod 4), p >= 13` (Symmetric Corollary, `v = 178`, `v = 218`)

- **Even order modulo `p` (including the symmetry involution `g = -1`):** Since `h = 1`, each parity row has entries in `{-1, +1}` constant off `j = 0`, so its row sum has magnitude at least `p - 2`. Yet its magnitude is at most `sqrt(4p) = 2 sqrt(p)`. Since `(p - 2)^2 - 4p = (p - 4)^2 - 12 > 0` for every `p >= 13`, this is a contradiction. This proves the general symmetric PGP corollary for all primes `p = 1 (mod 4), p >= 13` (covering `p = 89` at `v = 178` and `p = 109` at `v = 218`).
- **Odd order at `v = 178` (`|(Z/178Z)^x| = 88 = 8 * 11`, prior work in `vatskishan03/Hadamard`):** The only nontrivial odd order is `11`, partitioning `Z/178Z` into two singletons (`0, 89`) and sixteen 11-orbits. Because `2 * 178 = 356 = 16^2 + 10^2` uniquely, the negative-entry counts are `81, 97` (for sum `+/- 16`) and `84, 94` (for sum `+/- 10`), whose residues modulo `11` are `{4, 9, 7, 6}`, disjoint from `{0, 1, 2}`. Only **`g = 1`** survives.
- **Odd orders `9` and `27` at `v = 218` (`|(Z/218Z)^x| = 108 = 4 * 27`, prior work in `vatskishan03/Hadamard`):** Any multiplier of order `9` or `27` has two singletons (`0, 109`) and all remaining orbits of size divisible by `9`. Because `2 * 218 = 436 = 20^2 + 6^2` uniquely, the word with row sum `+/- 6` has `106 = 7 (mod 9)` or `112 = 4 (mod 9)` negative entries, neither in `{0, 1, 2} (mod 9)`. Only the order-3 subgroup **`g in {1, 45, 63}`** survives.
