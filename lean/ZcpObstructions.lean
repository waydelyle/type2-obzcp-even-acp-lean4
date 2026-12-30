/-
  ZcpObstructions.lean
  Pure Init-only Lean 4.36.0 universal algebraic obstruction theorems (ZERO sorry, ZERO native_decide):
    1. Parseval polynomial identity & Golay energy bound (`polyEval_sq_eq`, `golay_polyEval_sq_le`)
    2. Standard Golay doublings (`concat_golay_pair`, `interleave_golay_pair`)
    3. Chen & Li Impossibility Theorem A (`chen_li_impossibility_A`, same-end 2+1 deletion on
       concatenated Golay pair `G = 2M`, `M >= 6`, cannot be optimal)
    4. Chen & Li Impossibility Theorem B (`chen_li_impossibility_B`, two-end 2+1 deletion on
       concatenated Golay pair `G = 2M`, even `M >= 4`, cannot be optimal)
    5. Chen & Li Impossibility Theorem C (`chen_li_impossibility_C`, same-end 2+1 deletion on
       interleaved Golay pair `G = 2M`, even `M >= 4`, cannot be optimal)
    6. `N = 5` Concatenation Forcing (`n5_zopt_is_sym_concat`: every Z-optimal Type-II OB-ZCP
       of length 5 satisfies `IsSymConcat A B 2`)
-/

import ZcpCore
import ZcpTheorems

namespace Zcp

-- ============================================================================
-- Section 1: Pure-Init Polynomial Evaluation & Parity Helpers
-- ============================================================================

/-- Sign power `s^i` for `s in {1, -1}`. -/
def powSign (s : Int) (i : Nat) : Int :=
  if i % 2 = 0 then 1 else s

theorem powSign_zero (s : Int) : powSign s 0 = 1 := rfl

theorem powSign_succ {s : Int} (hs : s = 1 ∨ s = -1) (i : Nat) :
    powSign s (i + 1) = s * powSign s i := by
  unfold powSign
  by_cases h : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte]
    rcases hs with rfl | rfl <;> decide

theorem powSign_pm {s : Int} (hs : s = 1 ∨ s = -1) (i : Nat) :
    powSign s i = 1 ∨ powSign s i = -1 := by
  unfold powSign
  split
  · exact Or.inl rfl
  · exact hs

/-- Horner evaluation of a sequence `xs` as a polynomial at `s in {1, -1}`. -/
def polyEval : List Int -> Int -> Int
  | [], _ => 0
  | x :: xs, s => x + s * polyEval xs s

theorem polyEval_eq_sumRange {s : Int} (hs : s = 1 ∨ s = -1) (xs : List Int) :
    polyEval xs s = sumRange xs.length (fun i => xs.getD i 0 * powSign s i) := by
  induction xs with
  | nil => simp [polyEval, sumRange]
  | cons x xs ih =>
    simp only [polyEval, List.length_cons]
    rw [sumRange_succ_shift]
    simp only [List.getD_cons_zero, List.getD_cons_succ, powSign_zero, Int.mul_one]
    rw [ih]
    have hmul : ∀ n (f : Nat -> Int), s * sumRange n f = sumRange n (fun i => s * f i) := by
      intro n f
      induction n with
      | zero => simp [sumRange]
      | succ k ihk =>
        simp only [sumRange, Int.mul_add, ihk]
    rw [hmul]
    congr 1
    apply sumRange_congr
    intro i _
    rw [powSign_succ hs i]
    rcases hs with rfl | rfl <;> simp [Int.mul_neg, Int.neg_mul]

/-- Weighted autocorrelation sum `sum_{u=1}^{n-1} s^u * aacf xs u`. -/
def weightedAacfSum (xs : List Int) (s : Int) : Int :=
  sumRange (xs.length - 1) (fun u => powSign s (u + 1) * aacf xs (u + 1))

private theorem weightedAacfSum_cons {s : Int} (hs : s = 1 ∨ s = -1) (x : Int) (xs : List Int) :
    weightedAacfSum (x :: xs) s = weightedAacfSum xs s + x * (s * polyEval xs s) := by
  cases xs with
  | nil =>
    simp [weightedAacfSum, polyEval, sumRange]
  | cons y ys =>
    unfold weightedAacfSum
    simp only [List.length_cons, Nat.add_sub_cancel]
    have hsplit : sumRange (ys.length + 1) (fun u => powSign s (u + 1) * aacf (x :: y :: ys) (u + 1)) =
                  sumRange (ys.length + 1) (fun u =>
                    powSign s (u + 1) * aacf (y :: ys) (u + 1) +
                    powSign s (u + 1) * (x * (y :: ys).getD u 0)) := by
      apply sumRange_congr
      intro u hu
      have hdrop := aacf_drop_one (x :: y :: ys) (u + 1) (by omega)
      have hlt : u + 1 < (x :: y :: ys).length := by simp [List.length_cons]; omega
      simp only [hlt, ↓reduceIte, List.drop_succ_cons, List.drop_zero, List.getD_cons_zero,
                 List.getD_cons_succ] at hdrop
      have heq : aacf (x :: y :: ys) (u + 1) = aacf (y :: ys) (u + 1) + x * (y :: ys).getD u 0 := by
        omega
      rw [heq, Int.mul_add]
    rw [hsplit, sumRange_add]
    have hfirst : sumRange (ys.length + 1) (fun u => powSign s (u + 1) * aacf (y :: ys) (u + 1)) =
                  sumRange ys.length (fun u => powSign s (u + 1) * aacf (y :: ys) (u + 1)) := by
      simp only [sumRange]
      have hz : aacf (y :: ys) (ys.length + 1) = 0 := aacf_ge_len (by simp [List.length_cons])
      rw [hz]; simp
    rw [hfirst]
    congr 1
    rw [polyEval_eq_sumRange hs (y :: ys)]
    simp only [List.length_cons]
    have hmul : ∀ n (c : Int) (f : Nat -> Int), c * sumRange n f = sumRange n (fun i => c * f i) := by
      intro n c f
      induction n with
      | zero => simp [sumRange]
      | succ k ihk => simp only [sumRange, Int.mul_add, ihk]
    rw [hmul, hmul]
    apply sumRange_congr
    intro u _
    rw [powSign_succ hs u]
    rcases hs with rfl | rfl <;> simp [Int.mul_neg, Int.neg_mul, Int.mul_comm, Int.mul_left_comm]

/-- Exact Parseval identity at `s in {1, -1}` for any binary sequence `xs`:
    `(polyEval xs s)^2 = xs.length + 2 * weightedAacfSum xs s`. -/
theorem polyEval_sq_eq {xs : List Int} (hbx : IsBinary xs) {s : Int} (hs : s = 1 ∨ s = -1) :
    polyEval xs s * polyEval xs s = (xs.length : Int) + 2 * weightedAacfSum xs s := by
  induction xs with
  | nil => simp [polyEval, weightedAacfSum, sumRange]
  | cons x xs ih =>
    have hx : x = 1 ∨ x = -1 := hbx x (List.mem_cons_self ..)
    have hxs : IsBinary xs := fun z hz => hbx z (List.mem_cons_of_mem _ hz)
    have ih' := ih hxs
    simp only [polyEval, List.length_cons]
    rw [weightedAacfSum_cons hs x xs]
    have hx2 : x * x = 1 := by rcases hx with rfl | rfl <;> decide
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> decide
    have hexp : (x + s * polyEval xs s) * (x + s * polyEval xs s) =
                x * x + 2 * (x * (s * polyEval xs s)) + (s * s) * (polyEval xs s * polyEval xs s) := by
      have h1 : (x + s * polyEval xs s) * (x + s * polyEval xs s) =
                x * x + x * (s * polyEval xs s) + (s * polyEval xs s) * x +
                (s * polyEval xs s) * (s * polyEval xs s) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
      have h2 : (s * polyEval xs s) * x = x * (s * polyEval xs s) := Int.mul_comm _ _
      have h3 : (s * polyEval xs s) * (s * polyEval xs s) =
                (s * s) * (polyEval xs s * polyEval xs s) := by
        rcases hs with rfl | rfl <;> simp [Int.mul_neg, Int.neg_mul]
      rw [h1, h2, h3]; omega
    rw [hexp, hx2, hs2, Int.one_mul, ih']
    omega

/-- Golay energy bound at `s in {1, -1}`: `(polyEval c s)^2 <= 2 * c.length`. -/
theorem golay_polyEval_sq_le {c d : List Int} (hg : IsGolayPair c d) {s : Int} (hs : s = 1 ∨ s = -1) :
    polyEval c s * polyEval c s ≤ 2 * (c.length : Int) := by
  rcases hg with ⟨hbc, hbd, _, hlen, hzero⟩
  have hc := polyEval_sq_eq hbc hs
  have hd := polyEval_sq_eq hbd hs
  have hsum_w : weightedAacfSum c s + weightedAacfSum d s = 0 := by
    unfold weightedAacfSum
    rw [hlen, ← sumRange_add]
    have hz : ∀ n, n ≤ c.length - 1 ->
        sumRange n (fun u => powSign s (u + 1) * aacf c (u + 1) + powSign s (u + 1) * aacf d (u + 1)) = 0 := by
      intro n hn
      induction n with
      | zero => rfl
      | succ k ihk =>
        simp only [sumRange]
        rw [ihk (by omega)]
        have hk := hzero (k + 1) (by omega) (by omega)
        have hfac : powSign s (k + 1) * aacf c (k + 1) + powSign s (k + 1) * aacf d (k + 1) =
                    powSign s (k + 1) * (aacf c (k + 1) + aacf d (k + 1)) := by
          rw [← Int.mul_add]
        rw [hfac, hk]; simp
    exact hz (c.length - 1) (Nat.le_refl _)
  have hdsq : 0 ≤ polyEval d s * polyEval d s := by
    by_cases h0 : 0 ≤ polyEval d s
    · exact Int.mul_nonneg h0 h0
    · have h1 : 0 ≤ -(polyEval d s) := by omega
      have h2 := Int.mul_nonneg h1 h1
      rw [Int.neg_mul_neg] at h2
      exact h2
  omega

/-- Parity lemma: a sum of `n` values in `{-1, +1}` has the same parity as `n`. -/
theorem sumRange_pm_mod2 {n : Nat} {f : Nat -> Int}
    (hf : ∀ i, i < n -> f i = 1 ∨ f i = -1) :
    sumRange n f % 2 = (n : Int) % 2 := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => hf i (by omega))
    rcases hf k (by omega) with hk | hk <;> rw [hk] <;> omega

/-- Parity of `aacf xs u`: for any binary sequence `xs`, `aacf xs u` has parity `(xs.length - u) % 2`. -/
theorem aacf_mod2 {xs : List Int} (hbx : IsBinary xs) (u : Nat) :
    aacf xs u % 2 = ((xs.length - u : Nat) : Int) % 2 := by
  rw [aacf_eq_sumRange]
  apply sumRange_pm_mod2
  intro i hi
  exact pm_mul_pm (isBinary_getD hbx (by omega)) (isBinary_getD hbx (by omega))

/-- Standard doubling of a Golay pair by concatenation yields a Golay pair of length `2 * M`. -/
theorem concat_golay_pair {c d : List Int} (hg : IsGolayPair c d) :
    IsGolayPair (c ++ d) (c ++ negSeq d) := by
  rcases hg with ⟨hbc, hbd, hM, hlen, hzero⟩
  refine ⟨isBinary_append hbc hbd, isBinary_append hbc (isBinary_negSeq hbd), ?_, ?_, ?_⟩
  · simp; omega
  · simp [negSeq_length, hlen]
  · intro u hu1 hu2
    rw [concat_aacf_sum]
    by_cases hlt : u < c.length
    · rw [hzero u hu1 hlt]; rfl
    · rw [aacf_ge_len (by omega), aacf_ge_len (by omega)]; rfl

-- ============================================================================
-- Section 2: Chen & Li Impossibility Theorem A (Same-End Deletion on Concatenated GCP)
-- ============================================================================

private theorem three_term_force_eq {c0 c1 cu cu1 : Int}
    (h0 : c0 = 1 ∨ c0 = -1) (h1 : c1 = 1 ∨ c1 = -1)
    (hu : cu = 1 ∨ cu = -1) (hu1 : cu1 = 1 ∨ cu1 = -1)
    (hopt : -(c0 * cu + c1 * cu1 + c0 * cu) = 1 ∨ -(c0 * cu + c1 * cu1 + c0 * cu) = -1) :
    cu1 = -(c0 * c1) * cu := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
  rcases hu with rfl | rfl <;> rcases hu1 with rfl | rfl <;>
  simp at hopt ⊢

/-- Chen & Li Impossibility Theorem A:
    For ANY Golay pair `(c, d)` of length `M >= 6`, forming the concatenated Golay pair
    `a = c ++ d`, `b = c ++ negSeq d` (length `G = 2M`), the same-end 2+1 deletion
    `(a.drop 2, b.drop 1)` CANNOT be an uneven almost-complementary pair (equivalently,
    the resulting length `4M - 3` Type-II OB-ZCP CANNOT be optimal). -/
theorem chen_li_impossibility_A {c d : List Int}
    (hg : IsGolayPair c d) (hM : c.length ≥ 6) :
    ¬ IsUnevenAlmostComplementary ((c ++ d).drop 2) ((c ++ negSeq d).drop 1) := by
  intro hopt
  have hba_cd := concat_golay_pair hg
  rcases hg with ⟨hbc, hbd, _, hlen, hzero⟩
  rcases hopt with ⟨_, _, _, _, hlag⟩
  let a := c ++ d
  let b := c ++ negSeq d
  have hlenA : a.length = 2 * c.length := by simp [a, hlen]; omega
  let c0 := c.getD 0 0
  let c1 := c.getD 1 0
  let s := -(c0 * c1)
  have hc0 : c0 = 1 ∨ c0 = -1 := isBinary_getD hbc (by omega)
  have hc1 : c1 = 1 ∨ c1 = -1 := isBinary_getD hbc (by omega)
  have hs : s = 1 ∨ s = -1 := pm_neg (pm_mul_pm hc0 hc1)
  have hstep : ∀ u, 1 ≤ u -> u ≤ c.length - 2 -> c.getD (u + 1) 0 = s * c.getD u 0 := by
    intro u hu1 hu2
    have hlu := hlag u hu1 (by rw [List.length_drop, hlenA]; omega)
    rw [chen_li_endpoint_3term_formula hba_cd (by rw [hlenA]; omega) hu1 (by rw [hlenA]; omega)] at hlu
    have hgetA : ∀ i, i < c.length -> a.getD i 0 = c.getD i 0 := by
      intro i hi
      rw [getD_eq_getElem (by rw [hlenA]; omega), getD_eq_getElem hi]
      simp [a, List.getElem_append_left hi]
    have hgetB : ∀ i, i < c.length -> b.getD i 0 = c.getD i 0 := by
      intro i hi
      have hlenB : b.length = 2 * c.length := by simp [b, negSeq_length, hlen]; omega
      rw [getD_eq_getElem (by rw [hlenB]; omega), getD_eq_getElem hi]
      simp [b, List.getElem_append_left hi]
    rw [hgetA 0 (by omega), hgetA u (by omega), hgetA 1 (by omega),
        hgetA (u + 1) (by omega), hgetB 0 (by omega), hgetB u (by omega)] at hlu
    exact three_term_force_eq hc0 hc1 (isBinary_getD hbc (by omega)) (isBinary_getD hbc (by omega)) hlu
  have hterm : ∀ i, 1 ≤ i -> i < c.length -> c.getD i 0 * powSign s i = -c0 := by
    intro i hi1 hi2
    induction i with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        have hp1 : powSign s 1 = s := by simp [powSign]
        rw [hp1]
        show c1 * (-(c0 * c1)) = -c0
        rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;> rw [h0, h1] <;> decide
      · have ih' := ih (by omega) (by omega)
        rw [hstep k (by omega) (by omega), powSign_succ hs k]
        have hs2 : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> decide
        have hre : s * c.getD k 0 * (s * powSign s k) = (s * s) * (c.getD k 0 * powSign s k) := by
          rcases hs with h | h <;> rw [h] <;> simp [Int.mul_neg, Int.neg_mul]
        rw [hre, hs2, Int.one_mul, ih']
  have heval : polyEval c s = c0 + ((c.length - 1 : Nat) : Int) * (-c0) := by
    rw [polyEval_eq_sumRange hs c]
    have hM1 : c.length = (c.length - 1) + 1 := by omega
    conv => lhs; rw [hM1]
    rw [sumRange_succ_shift]
    simp only [powSign_zero, Int.mul_one]
    congr 1
    have hconst : ∀ n, n ≤ c.length - 1 ->
        sumRange n (fun i => c.getD (i + 1) 0 * powSign s (i + 1)) = (n : Int) * (-c0) := by
      intro n hn
      induction n with
      | zero => simp [sumRange]
      | succ k ihk =>
        simp only [sumRange]
        rw [ihk (by omega), hterm (k + 1) (by omega) (by omega)]
        rcases hc0 with h | h <;> rw [h] <;> omega
    exact hconst (c.length - 1) (Nat.le_refl _)
  have hsq_le := golay_polyEval_sq_le ⟨hbc, hbd, by omega, hlen, hzero⟩ hs
  rw [heval] at hsq_le
  have hval_sq : (c0 + ((c.length - 1 : Nat) : Int) * (-c0)) *
                 (c0 + ((c.length - 1 : Nat) : Int) * (-c0)) =
                 ((c.length : Int) - 2) * ((c.length : Int) - 2) := by
    rcases hc0 with h | h <;> rw [h]
    · have h1 : (1 : Int) + ((c.length - 1 : Nat) : Int) * (-1) = -((c.length : Int) - 2) := by omega
      rw [h1, Int.neg_mul_neg]
    · have h1 : (-1 : Int) + ((c.length - 1 : Nat) : Int) * (- -1) = (c.length : Int) - 2 := by omega
      rw [h1]
  rw [hval_sq] at hsq_le
  have hnonneg : (0 : Int) ≤ ((c.length : Int) - 6) * (c.length : Int) :=
    Int.mul_nonneg (by omega) (by omega)
  have halg : ((c.length : Int) - 2) * ((c.length : Int) - 2) - 2 * (c.length : Int) =
              ((c.length : Int) - 6) * (c.length : Int) + 4 := by
    have h1 : ((c.length : Int) - 2) * ((c.length : Int) - 2) =
              (c.length : Int) * (c.length : Int) - 4 * (c.length : Int) + 4 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h2 : ((c.length : Int) - 6) * (c.length : Int) =
              (c.length : Int) * (c.length : Int) - 6 * (c.length : Int) := by
      rw [Int.sub_mul]
    omega
  omega

-- ============================================================================
-- Section 3: Chen & Li Impossibility Theorem B (Two-End Deletion on Concatenated GCP)
-- ============================================================================

/-- Exact 3-term formula for two-end 2+1 deletion `(a.drop 1 |>.dropLast, b.drop 1)`
    on ANY Golay pair `(a, b)` of length `G >= 3`. -/
theorem chen_li_twoend_3term_formula {a b : List Int}
    (hg : IsGolayPair a b) (hG : a.length ≥ 3) {u : Nat} (hu1 : 1 ≤ u) (hu2 : u ≤ a.length - 2) :
    aacf (a.drop 1).dropLast u + aacf (b.drop 1) u =
      -(a.getD 0 0 * a.getD u 0 + a.getD (a.length - 1 - u) 0 * a.getD (a.length - 1) 0 +
        b.getD 0 0 * b.getD u 0) := by
  rcases hg with ⟨_, _, _, hlen, hzero⟩
  have hdl1 : (a.drop 1).length = a.length - 1 := List.length_drop
  rw [aacf_dropLast (a.drop 1) u hu1 (by omega), aacf_drop_one a u hu1, aacf_drop_one b u hu1]
  have h1 : u < (a.drop 1).length := by omega
  have h2 : u < a.length := by omega
  have h3 : u < b.length := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  have hg1 : (a.drop 1).getD ((a.drop 1).length - 1 - u) 0 = a.getD (a.length - 1 - u) 0 := by
    rw [getD_eq_getElem (by omega), getD_eq_getElem (by omega), List.getElem_drop]
    congr 1; omega
  have hg2 : (a.drop 1).getD ((a.drop 1).length - 1) 0 = a.getD (a.length - 1) 0 := by
    rw [getD_eq_getElem (by omega), getD_eq_getElem (by omega), List.getElem_drop]
    congr 1; omega
  rw [hg1, hg2]
  have hz := hzero u hu1 h2
  omega

/-- Chen & Li Impossibility Theorem B:
    For ANY Golay pair `(c, d)` of EVEN length `M >= 4`, forming the concatenated Golay pair
    `a = c ++ d`, `b = c ++ negSeq d` (length `G = 2M`), the two-end 2+1 deletion
    `((a.drop 1).dropLast, b.drop 1)` CANNOT be an uneven almost-complementary pair. -/
theorem chen_li_impossibility_B {c d : List Int}
    (hg : IsGolayPair c d) (hM : c.length ≥ 4) (heven : c.length % 2 = 0) :
    ¬ IsUnevenAlmostComplementary (((c ++ d).drop 1).dropLast) ((c ++ negSeq d).drop 1) := by
  intro hopt
  have hba_cd := concat_golay_pair hg
  rcases hg with ⟨hbc, hbd, _, hlen, hzero⟩
  rcases hopt with ⟨_, _, _, _, hlag⟩
  let a := c ++ d
  let b := c ++ negSeq d
  have hlenA : a.length = 2 * c.length := by simp [a, hlen]; omega
  let c0 := c.getD 0 0
  let dm := d.getD (c.length - 1) 0
  let eps := -(c0 * dm)
  have hc0 : c0 = 1 ∨ c0 = -1 := isBinary_getD hbc (by omega)
  have hdm : dm = 1 ∨ dm = -1 := isBinary_getD hbd (by omega)
  have heps : eps = 1 ∨ eps = -1 := pm_neg (pm_mul_pm hc0 hdm)
  have hd_rel : ∀ u, 1 ≤ u -> u ≤ c.length - 1 -> d.getD (c.length - 1 - u) 0 = eps * c.getD u 0 := by
    intro u hu1 hu2
    have hlu := hlag u hu1 (by rw [List.length_dropLast, List.length_drop, hlenA]; omega)
    rw [chen_li_twoend_3term_formula hba_cd (by rw [hlenA]; omega) hu1 (by rw [hlenA]; omega)] at hlu
    have hgetA_l : ∀ i, i < c.length -> a.getD i 0 = c.getD i 0 := by
      intro i hi
      rw [getD_eq_getElem (by rw [hlenA]; omega), getD_eq_getElem hi]
      simp [a, List.getElem_append_left hi]
    have hgetB_l : ∀ i, i < c.length -> b.getD i 0 = c.getD i 0 := by
      intro i hi
      have hlenB : b.length = 2 * c.length := by simp [b, negSeq_length, hlen]; omega
      rw [getD_eq_getElem (by rw [hlenB]; omega), getD_eq_getElem hi]
      simp [b, List.getElem_append_left hi]
    have hgetA_r : ∀ i, i < c.length -> a.getD (c.length + i) 0 = d.getD i 0 := by
      intro i hi
      rw [getD_eq_getElem (by rw [hlenA]; omega), getD_eq_getElem (by omega)]
      simp [a, List.getElem_append_right (Nat.le_add_right c.length i)]
    have hidx1 : a.length - 1 - u = c.length + (c.length - 1 - u) := by omega
    have hidx2 : a.length - 1 = c.length + (c.length - 1) := by omega
    rw [hgetA_l 0 (by omega), hgetA_l u (by omega), hgetB_l 0 (by omega), hgetB_l u (by omega),
        hidx1, hidx2, hgetA_r (c.length - 1 - u) (by omega), hgetA_r (c.length - 1) (by omega)] at hlu
    have hcomm : d.getD (c.length - 1 - u) 0 * dm = dm * d.getD (c.length - 1 - u) 0 := Int.mul_comm _ _
    rw [hcomm] at hlu
    exact three_term_force_eq hc0 hdm (isBinary_getD hbc (by omega)) (isBinary_getD hbd (by omega)) hlu
  have hdm_opp : dm = -(eps * c0) := by
    show dm = -(-(c0 * dm) * c0)
    rcases hc0 with h0 | h0 <;> rcases hdm with h1 | h1 <;> rw [h0, h1] <;> decide
  have haacf_d2 : aacf d 2 = aacf c 2 - 2 * (c0 * c.getD 2 0) := by
    rw [aacf_eq_sumRange d 2, aacf_eq_sumRange c 2, hlen]
    have hM2 : c.length - 2 = (c.length - 3) + 1 := by omega
    rw [hM2]
    conv => lhs; simp only [sumRange]
    conv => rhs; rw [sumRange_succ_shift]
    have hlast_d : d.getD (c.length - 3) 0 * d.getD (c.length - 3 + 2) 0 = -(c0 * c.getD 2 0) := by
      have hi2 : c.length - 3 + 2 = c.length - 1 := by omega
      have hi1 : c.length - 3 = c.length - 1 - 2 := by omega
      rw [hi2, hi1, hd_rel 2 (by omega) (by omega)]
      show eps * c.getD 2 0 * dm = -(c0 * c.getD 2 0)
      rw [hdm_opp]
      rcases heps with h | h <;> rcases hc0 with h0 | h0 <;>
      rcases isBinary_getD hbc (i := 2) (by omega) with h2 | h2 <;>
      rw [h, h0, h2] <;> decide
    have hbody : sumRange (c.length - 3) (fun i => d.getD i 0 * d.getD (i + 2) 0) =
                 sumRange (c.length - 3) (fun j => c.getD (j + 1) 0 * c.getD (j + 1 + 2) 0) := by
      rw [← sumRange_reverse (c.length - 3) (fun j => c.getD (j + 1) 0 * c.getD (j + 1 + 2) 0)]
      apply sumRange_congr
      intro i hi
      have hdi : d.getD i 0 = eps * c.getD (c.length - 1 - i) 0 := by
        have h1 : i = c.length - 1 - (c.length - 1 - i) := by omega
        conv => lhs; rw [h1]
        exact hd_rel (c.length - 1 - i) (by omega) (by omega)
      have hdi2 : d.getD (i + 2) 0 = eps * c.getD (c.length - 3 - i) 0 := by
        have h2 : i + 2 = c.length - 1 - (c.length - 3 - i) := by omega
        conv => lhs; rw [h2]
        exact hd_rel (c.length - 3 - i) (by omega) (by omega)
      have idx1 : c.length - 3 - 1 - i + 1 = c.length - 3 - i := by omega
      have idx2 : c.length - 3 - i + 2 = c.length - 1 - i := by omega
      rw [hdi, hdi2, idx1, idx2]
      rcases heps with h | h <;> rcases isBinary_getD hbc (i := c.length - 1 - i) (by omega) with ha | ha <;>
      rcases isBinary_getD hbc (i := c.length - 3 - i) (by omega) with hb | hb <;>
      rw [h, ha, hb] <;> decide
    rw [hbody, hlast_d]
    simp only [Nat.zero_add]
    change _ + -(c0 * c.getD 2 0) = c0 * c.getD 2 0 + _ - _
    omega
  have hz2 := hzero 2 (by omega) (by omega)
  have hmod2 := aacf_mod2 hbc 2
  have heven2 : ((c.length - 2 : Nat) : Int) % 2 = 0 := by omega
  rw [heven2] at hmod2
  rcases pm_mul_pm hc0 (isBinary_getD hbc (i := 2) (by omega)) with hprod | hprod <;> omega

-- ============================================================================
-- Section 4: Chen & Li Impossibility Theorem C (Same-End Deletion on Interleaved GCP)
-- ============================================================================

private theorem interleave_aacf_sum_odd {c d : List Int} (hlen : c.length = d.length) (t : Nat) :
    aacf (interleave c d) (2 * t + 1) + aacf (interleave c (negSeq d)) (2 * t + 1) = 0 := by
  have hlen1 : (interleave c d).length = 2 * c.length := interleave_length hlen
  have hlen2 : (interleave c (negSeq d)).length = 2 * c.length :=
    interleave_length (by rw [negSeq_length, hlen])
  rw [aacf_eq_sumRange, aacf_eq_sumRange, hlen1, hlen2, ← sumRange_add]
  have hzero_term : ∀ i, i < 2 * c.length - (2 * t + 1) ->
      (interleave c d).getD i 0 * (interleave c d).getD (i + (2 * t + 1)) 0 +
      (interleave c (negSeq d)).getD i 0 * (interleave c (negSeq d)).getD (i + (2 * t + 1)) 0 = 0 := by
    intro i _
    have hnd : c.length = (negSeq d).length := by rw [negSeq_length, hlen]
    by_cases hev : i % 2 = 0
    · obtain ⟨r, hr⟩ : ∃ r, i = 2 * r := ⟨i / 2, by omega⟩
      subst hr
      have hidx : 2 * r + (2 * t + 1) = 2 * (r + t) + 1 := by omega
      rw [hidx, interleave_getD_even hlen r, interleave_getD_odd hlen (r + t),
          interleave_getD_even hnd r, interleave_getD_odd hnd (r + t), negSeq_getD]
      rw [Int.mul_neg]; omega
    · obtain ⟨r, hr⟩ : ∃ r, i = 2 * r + 1 := ⟨i / 2, by omega⟩
      subst hr
      have hidx : 2 * r + 1 + (2 * t + 1) = 2 * (r + t + 1) := by omega
      rw [hidx, interleave_getD_odd hlen r, interleave_getD_even hlen (r + t + 1),
          interleave_getD_odd hnd r, interleave_getD_even hnd (r + t + 1), negSeq_getD]
      rw [Int.neg_mul]; omega
  exact sumRange_zero_of hzero_term

/-- Standard doubling of a Golay pair by interleaving yields a Golay pair of length `2 * M`. -/
theorem interleave_golay_pair {c d : List Int} (hg : IsGolayPair c d) :
    IsGolayPair (interleave c d) (interleave c (negSeq d)) := by
  rcases hg with ⟨hbc, hbd, hM, hlen, hzero⟩
  have hlen' : c.length = d.length := hlen.symm
  have hnd : c.length = (negSeq d).length := by rw [negSeq_length, hlen]
  refine ⟨isBinary_interleave hbc hbd, isBinary_interleave hbc (isBinary_negSeq hbd),
          ?_, ?_, ?_⟩
  · rw [interleave_length hlen']; omega
  · rw [interleave_length hlen', interleave_length hnd]
  · intro u hu1 hu2
    rw [interleave_length hlen'] at hu2
    by_cases hev : u % 2 = 0
    · obtain ⟨t, ht⟩ : ∃ t, u = 2 * t := ⟨u / 2, by omega⟩
      subst ht
      unfold aacf
      rw [interleave_drop hlen' t, interleave_drop hnd t]
      have hdl1 : (c.drop t).length = (d.drop t).length := by simp [List.length_drop, hlen]
      have hdl2 : (c.drop t).length = ((negSeq d).drop t).length := by simp [List.length_drop, hnd]
      rw [dotSum_interleave hlen' hdl1, dotSum_interleave hnd hdl2]
      have ha1 : dotSum c (c.drop t) = aacf c t := rfl
      have ha2 : dotSum d (d.drop t) = aacf d t := rfl
      have ha3 : dotSum (negSeq d) ((negSeq d).drop t) = aacf d t := by
        show aacf (negSeq d) t = aacf d t
        exact aacf_neg d t
      rw [ha1, ha2, ha3]
      have hz := hzero t (by omega) (by omega)
      omega
    · obtain ⟨t, ht⟩ : ∃ t, u = 2 * t + 1 := ⟨u / 2, by omega⟩
      subst ht
      exact interleave_aacf_sum_odd hlen' t

/-- Chen & Li Impossibility Theorem C:
    For ANY Golay pair `(c, d)` of EVEN length `M >= 4`, forming the interleaved Golay pair
    `a = interleave c d`, `b = interleave c (negSeq d)` (length `G = 2M`), the same-end 2+1
    deletion `(a.drop 2, b.drop 1)` CANNOT be an uneven almost-complementary pair. -/
theorem chen_li_impossibility_C {c d : List Int}
    (hg : IsGolayPair c d) (hM : c.length ≥ 4) (heven : c.length % 2 = 0) :
    ¬ IsUnevenAlmostComplementary ((interleave c d).drop 2) ((interleave c (negSeq d)).drop 1) := by
  intro hopt
  have hba_cd := interleave_golay_pair hg
  rcases hg with ⟨hbc, hbd, _, hlen, hzero⟩
  rcases hopt with ⟨_, _, _, _, hlag⟩
  have hlen' : c.length = d.length := hlen.symm
  have hnd : c.length = (negSeq d).length := by rw [negSeq_length, hlen]
  let a := interleave c d
  let b := interleave c (negSeq d)
  have hlenA : a.length = 2 * c.length := interleave_length hlen'
  let c0 := c.getD 0 0
  let d0 := d.getD 0 0
  let eps := -(c0 * d0)
  have hc0 : c0 = 1 ∨ c0 = -1 := isBinary_getD hbc (by omega)
  have hd0 : d0 = 1 ∨ d0 = -1 := isBinary_getD hbd (by omega)
  have heps : eps = 1 ∨ eps = -1 := pm_neg (pm_mul_pm hc0 hd0)
  have hd_rel : ∀ t, 1 ≤ t -> t ≤ c.length - 1 -> d.getD t 0 = eps * c.getD t 0 := by
    intro t ht1 ht2
    have hlu := hlag (2 * t) (by omega) (by rw [List.length_drop, hlenA]; omega)
    rw [chen_li_endpoint_3term_formula hba_cd (by rw [hlenA]; omega) (by omega) (by rw [hlenA]; omega)] at hlu
    have h0a : a.getD 0 0 = c0 := interleave_getD_even hlen' 0
    have h1a : a.getD 1 0 = d0 := interleave_getD_odd hlen' 0
    have h2ta : a.getD (2 * t) 0 = c.getD t 0 := interleave_getD_even hlen' t
    have h2t1a : a.getD (2 * t + 1) 0 = d.getD t 0 := interleave_getD_odd hlen' t
    have h0b : b.getD 0 0 = c0 := interleave_getD_even hnd 0
    have h2tb : b.getD (2 * t) 0 = c.getD t 0 := interleave_getD_even hnd t
    rw [h0a, h1a, h2ta, h2t1a, h0b, h2tb] at hlu
    exact three_term_force_eq hc0 hd0 (isBinary_getD hbc (by omega)) (isBinary_getD hbd (by omega)) hlu
  have hd0_opp : d0 = -(eps * c0) := by
    show d0 = -(-(c0 * d0) * c0)
    rcases hc0 with h0 | h0 <;> rcases hd0 with h1 | h1 <;> rw [h0, h1] <;> decide
  have haacf_d2 : aacf d 2 = aacf c 2 - 2 * (c0 * c.getD 2 0) := by
    rw [aacf_eq_sumRange d 2, aacf_eq_sumRange c 2, hlen]
    have hM2 : c.length - 2 = (c.length - 3) + 1 := by omega
    rw [hM2, sumRange_succ_shift, sumRange_succ_shift]
    simp only [Nat.zero_add]
    have h0_d : d.getD 0 0 * d.getD 2 0 = -(c0 * c.getD 2 0) := by
      show d0 * d.getD 2 0 = -(c0 * c.getD 2 0)
      rw [hd0_opp, hd_rel 2 (by omega) (by omega)]
      rcases heps with h | h <;> rcases hc0 with h0 | h0 <;>
      rcases isBinary_getD hbc (i := 2) (by omega) with h2 | h2 <;>
      rw [h, h0, h2] <;> decide
    have htail : sumRange (c.length - 3) (fun i => d.getD (i + 1) 0 * d.getD (i + 1 + 2) 0) =
                 sumRange (c.length - 3) (fun i => c.getD (i + 1) 0 * c.getD (i + 1 + 2) 0) := by
      apply sumRange_congr
      intro i hi
      rw [hd_rel (i + 1) (by omega) (by omega), hd_rel (i + 1 + 2) (by omega) (by omega)]
      rcases heps with h | h <;>
      rcases isBinary_getD hbc (i := i + 1) (by omega) with ha | ha <;>
      rcases isBinary_getD hbc (i := i + 1 + 2) (by omega) with hb | hb <;>
      rw [h, ha, hb] <;> decide
    rw [h0_d, htail]
    change -(c0 * c.getD 2 0) + _ = c0 * c.getD 2 0 + _ - _
    omega
  have hz2 := hzero 2 (by omega) (by omega)
  have hmod2 := aacf_mod2 hbc 2
  have heven2 : ((c.length - 2 : Nat) : Int) % 2 = 0 := by omega
  rw [heven2] at hmod2
  rcases pm_mul_pm hc0 (isBinary_getD hbc (i := 2) (by omega)) with hprod | hprod <;> omega

-- ============================================================================
-- Section 5: N = 5 Concatenation Forcing Theorem
-- ============================================================================

/-- Theorem (`N = 5` Concatenation Forcing):
    EVERY Z-optimal Type-II OB-ZCP `(A, B)` of length `N = 5` (`m = 2`) is AACF-equivalent
    to a concatenation pair (`IsSymConcat A B 2`, i.e., either `(A, B)` or `(A, B.reverse)`
    has a step-function sign product `A_i * B_i`). -/
theorem n5_zopt_is_sym_concat {A B : List Int}
    (hbA : IsBinary A) (hbB : IsBinary B)
    (hlenA : A.length = 5) (hlenB : B.length = 5)
    (hzcz : ∀ u, 3 ≤ u -> u ≤ 4 -> aacf A u + aacf B u = 0) :
    IsSymConcat A B 2 := by
  have hanti := zopt_antisymmetry (m := 2) hbA hbB (by omega) (by omega) hzcz
  have hanti0 := hanti 0 (by omega)
  have hanti1 := hanti 1 (by omega)
  have ha0 : A.getD 0 0 = 1 ∨ A.getD 0 0 = -1 := isBinary_getD hbA (by omega)
  have ha1 : A.getD 1 0 = 1 ∨ A.getD 1 0 = -1 := isBinary_getD hbA (by omega)
  have ha2 : A.getD 2 0 = 1 ∨ A.getD 2 0 = -1 := isBinary_getD hbA (by omega)
  have ha3 : A.getD 3 0 = 1 ∨ A.getD 3 0 = -1 := isBinary_getD hbA (by omega)
  have ha4 : A.getD 4 0 = 1 ∨ A.getD 4 0 = -1 := isBinary_getD hbA (by omega)
  have hb0 : B.getD 0 0 = 1 ∨ B.getD 0 0 = -1 := isBinary_getD hbB (by omega)
  have hb1 : B.getD 1 0 = 1 ∨ B.getD 1 0 = -1 := isBinary_getD hbB (by omega)
  have hb2 : B.getD 2 0 = 1 ∨ B.getD 2 0 = -1 := isBinary_getD hbB (by omega)
  have hb3 : B.getD 3 0 = 1 ∨ B.getD 3 0 = -1 := isBinary_getD hbB (by omega)
  have hb4 : B.getD 4 0 = 1 ∨ B.getD 4 0 = -1 := isBinary_getD hbB (by omega)
  have hd0_pm := pm_mul_pm ha0 hb0
  have hd1_pm := pm_mul_pm ha1 hb1
  have hd2_pm := pm_mul_pm ha2 hb2
  have hd4 : A.getD 4 0 * B.getD 4 0 = -(A.getD 0 0 * B.getD 0 0) := by
    rcases ha0 with h0 | h0 <;> rcases ha4 with h4 | h4 <;>
    rcases hb0 with g0 | g0 <;> rcases hb4 with g4 | g4 <;>
    (rw [h0, h4, g0, g4] at hanti0 ⊢; simp at hanti0 ⊢)
  have hd3 : A.getD 3 0 * B.getD 3 0 = -(A.getD 1 0 * B.getD 1 0) := by
    rcases ha1 with h1 | h1 <;> rcases ha3 with h3 | h3 <;>
    rcases hb1 with g1 | g1 <;> rcases hb3 with g3 | g3 <;>
    (rw [h1, h3, g1, g3] at hanti1 ⊢; simp at hanti1 ⊢)
  by_cases heq01 : A.getD 0 0 * B.getD 0 0 = A.getD 1 0 * B.getD 1 0
  · left
    by_cases hmid : A.getD 2 0 * B.getD 2 0 = A.getD 0 0 * B.getD 0 0
    · right
      refine ⟨A.getD 0 0 * B.getD 0 0, ?_, ?_⟩
      · intro i hi
        match i with
        | 0 => rfl
        | 1 => exact heq01.symm
        | 2 => exact hmid
        | _ + 3 => omega
      · intro i hi1 hi2
        match i with
        | 3 => rw [hd3, heq01]
        | 4 => exact hd4
        | 0 | 1 | 2 | _ + 5 => omega
    · left
      have hmid_neg : A.getD 2 0 * B.getD 2 0 = -(A.getD 0 0 * B.getD 0 0) := by
        rcases hd0_pm with h0 | h0 <;> rcases hd2_pm with h2 | h2 <;> omega
      refine ⟨A.getD 0 0 * B.getD 0 0, ?_, ?_⟩
      · intro i hi
        match i with
        | 0 => rfl
        | 1 => exact heq01.symm
        | _ + 2 => omega
      · intro i hi1 hi2
        match i with
        | 2 => exact hmid_neg
        | 3 => rw [hd3, heq01]
        | 4 => exact hd4
        | 0 | 1 | _ + 5 => omega
  · right
    have hd1_neg : A.getD 1 0 * B.getD 1 0 = -(A.getD 0 0 * B.getD 0 0) := by
      rcases hd0_pm with h0 | h0 <;> rcases hd1_pm with h1 | h1 <;> omega
    have hz3 := hzcz 3 (by omega) (by omega)
    rw [aacf_eq_sumRange A 3, aacf_eq_sumRange B 3, hlenA, hlenB] at hz3
    simp only [show 5 - 3 = 2 by rfl, sumRange, Nat.zero_add] at hz3
    have hrev_getD : ∀ i, i < 5 -> B.reverse.getD i 0 = B.getD (4 - i) 0 := by
      intro i hi
      have hi1 : i < B.reverse.length := by rw [List.length_reverse, hlenB]; exact hi
      rw [getD_eq_getElem hi1, getD_eq_getElem (by omega), List.getElem_reverse]
      congr 1; omega
    have hrev_eq01 : A.getD 0 0 * B.reverse.getD 0 0 = A.getD 1 0 * B.reverse.getD 1 0 := by
      rw [hrev_getD 0 (by omega), hrev_getD 1 (by omega)]
      simp only [show 4 - 0 = 4 by rfl, show 4 - 1 = 3 by rfl]
      simp only [show 1 + 3 = 4 by rfl] at hz3
      rcases hd0_pm with hc | hc
      · have h_b0 : B.getD 0 0 = A.getD 0 0 := by
          rcases ha0 with h | h <;> rcases hb0 with g | g <;> simp_all
        have h_b1 : B.getD 1 0 = -A.getD 1 0 := by
          have hd1' : A.getD 1 0 * B.getD 1 0 = -1 := by rw [hd1_neg, hc]
          rcases ha1 with h | h <;> rcases hb1 with g | g <;> simp_all
        have h_b3 : B.getD 3 0 = A.getD 3 0 := by
          have hd3' : A.getD 3 0 * B.getD 3 0 = 1 := by rw [hd3, hd1_neg, hc]; decide
          rcases ha3 with h | h <;> rcases hb3 with g | g <;> simp_all
        have h_b4 : B.getD 4 0 = -A.getD 4 0 := by
          have hd4' : A.getD 4 0 * B.getD 4 0 = -1 := by rw [hd4, hc]
          rcases ha4 with h | h <;> rcases hb4 with g | g <;> simp_all
        rw [h_b0, h_b1, h_b3, h_b4] at hz3
        rw [h_b3, h_b4]
        rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1 <;>
        rcases ha3 with h3 | h3 <;> rcases ha4 with h4 | h4 <;>
        simp_all
      · have h_b0 : B.getD 0 0 = -A.getD 0 0 := by
          rcases ha0 with h | h <;> rcases hb0 with g | g <;> simp_all
        have h_b1 : B.getD 1 0 = A.getD 1 0 := by
          have hd1' : A.getD 1 0 * B.getD 1 0 = 1 := by rw [hd1_neg, hc]; decide
          rcases ha1 with h | h <;> rcases hb1 with g | g <;> simp_all
        have h_b3 : B.getD 3 0 = -A.getD 3 0 := by
          have hd3' : A.getD 3 0 * B.getD 3 0 = -1 := by rw [hd3, hd1_neg, hc]; decide
          rcases ha3 with h | h <;> rcases hb3 with g | g <;> simp_all
        have h_b4 : B.getD 4 0 = A.getD 4 0 := by
          have hd4' : A.getD 4 0 * B.getD 4 0 = 1 := by rw [hd4, hc]; decide
          rcases ha4 with h | h <;> rcases hb4 with g | g <;> simp_all
        rw [h_b0, h_b1, h_b3, h_b4] at hz3
        rw [h_b3, h_b4]
        rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1 <;>
        rcases ha3 with h3 | h3 <;> rcases ha4 with h4 | h4 <;>
        simp_all
    have hrev_opp4 : A.getD 4 0 * B.reverse.getD 4 0 = -(A.getD 0 0 * B.reverse.getD 0 0) := by
      rw [hrev_getD 4 (by omega), hrev_getD 0 (by omega)]
      rcases ha0 with h0 | h0 <;> rcases ha4 with h4 | h4 <;>
      rcases hb0 with g0 | g0 <;> rcases hb4 with g4 | g4 <;>
      (rw [h0, h4, g0, g4] at hanti0 ⊢; simp at hanti0 ⊢)
    have hrev_opp3 : A.getD 3 0 * B.reverse.getD 3 0 = -(A.getD 1 0 * B.reverse.getD 1 0) := by
      rw [hrev_getD 3 (by omega), hrev_getD 1 (by omega)]
      rcases ha1 with h1 | h1 <;> rcases ha3 with h3 | h3 <;>
      rcases hb1 with g1 | g1 <;> rcases hb3 with g3 | g3 <;>
      (rw [h1, h3, g1, g3] at hanti1 ⊢; simp at hanti1 ⊢)
    have hr0_pm : A.getD 0 0 * B.reverse.getD 0 0 = 1 ∨ A.getD 0 0 * B.reverse.getD 0 0 = -1 := by
      rw [hrev_getD 0 (by omega)]; exact pm_mul_pm ha0 hb4
    have hr2_pm : A.getD 2 0 * B.reverse.getD 2 0 = 1 ∨ A.getD 2 0 * B.reverse.getD 2 0 = -1 := by
      rw [hrev_getD 2 (by omega)]; exact pm_mul_pm ha2 hb2
    by_cases hmid : A.getD 2 0 * B.reverse.getD 2 0 = A.getD 0 0 * B.reverse.getD 0 0
    · right
      refine ⟨A.getD 0 0 * B.reverse.getD 0 0, ?_, ?_⟩
      · intro i hi
        match i with
        | 0 => rfl
        | 1 => exact hrev_eq01.symm
        | 2 => exact hmid
        | _ + 3 => omega
      · intro i hi1 hi2
        match i with
        | 3 => rw [hrev_opp3, hrev_eq01]
        | 4 => exact hrev_opp4
        | 0 | 1 | 2 | _ + 5 => omega
    · left
      have hmid_neg : A.getD 2 0 * B.reverse.getD 2 0 = -(A.getD 0 0 * B.reverse.getD 0 0) := by
        rcases hr0_pm with h0 | h0 <;> rcases hr2_pm with h2 | h2 <;> omega
      refine ⟨A.getD 0 0 * B.reverse.getD 0 0, ?_, ?_⟩
      · intro i hi
        match i with
        | 0 => rfl
        | 1 => exact hrev_eq01.symm
        | _ + 2 => omega
      · intro i hi1 hi2
        match i with
        | 2 => exact hmid_neg
        | 3 => rw [hrev_opp3, hrev_eq01]
        | 4 => exact hrev_opp4
        | 0 | 1 | _ + 5 => omega

end Zcp
