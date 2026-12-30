/-
  ZcpCore.lean
  Pure Init-only Lean 4.36.0 core definitions and algebraic lemmas for:
    - Aperiodic autocorrelation function (AACF)
    - Periodic autocorrelation function (PACF)
    - Golay complementary pairs (GCPs)
    - Uneven-length almost-complementary binary pairs (Katz-Lee-Trunov Q4.4)
    - Gap-2 zero-correlation binary pairs (lengths m, m + 2)
    - Single-defect even-length almost-complementary binary pairs (KLT Def. 1.5(iii) / Q4.6)
    - Optimal odd-length Type-II binary Z-complementary pairs (Gu et al. Def. 7)
    - Periodic Golay pairs (PGPs)
    - Direct and symmetry-extended concatenation split predicates (`IsDirectConcat`, `IsSymConcat`)
    - Exact `sumRange` equivalences with textbook formulas
-/

namespace Zcp

/-- A binary sequence over {-1, +1} represented as `List Int`. -/
def IsBinary (xs : List Int) : Prop :=
  ∀ x ∈ xs, x = 1 ∨ x = -1

/-- Pointwise negation of an integer sequence. -/
def negSeq (xs : List Int) : List Int :=
  xs.map (fun x => -x)

/-- Exact integer inner product of two sequences (truncating to the shorter length). -/
def dotSum : List Int -> List Int -> Int
  | x :: xs, y :: ys => x * y + dotSum xs ys
  | _, _ => 0

/-- Exact integer aperiodic autocorrelation at shift `u`. -/
def aacf (xs : List Int) (u : Nat) : Int :=
  dotSum xs (xs.drop u)

/-- Cyclic left rotation of `xs` by `u` positions. -/
def rot (xs : List Int) (u : Nat) : List Int :=
  if xs.length = 0 then []
  else
    let k := u % xs.length
    xs.drop k ++ xs.take k

/-- Exact integer periodic autocorrelation at shift `u`. -/
def pacf (xs : List Int) (u : Nat) : Int :=
  dotSum xs (rot xs u)

/-- Interleave two sequences element-by-element. -/
def interleave : List Int -> List Int -> List Int
  | a :: as, b :: bs => a :: b :: interleave as bs
  | _, _ => []

/-- Explicit indexed sum `sum_{i=0}^{n-1} f i`, used to verify equivalence with textbook formulas. -/
def sumRange : Nat -> (Nat -> Int) -> Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Golay complementary pair of equal length `L >= 1`. -/
def IsGolayPair (a b : List Int) : Prop :=
  IsBinary a ∧ IsBinary b ∧
  a.length ≥ 1 ∧ b.length = a.length ∧
  ∀ u, 1 ≤ u -> u < a.length -> aacf a u + aacf b u = 0

/-- Uneven-length almost-complementary pair (Katz-Lee-Trunov Q4.4):
    lengths `(m, m + 1)` with `m >= 1` and `|R_x(u) + R_y(u)| = 1` for all `1 <= u <= m`. -/
def IsUnevenAlmostComplementary (x y : List Int) : Prop :=
  IsBinary x ∧ IsBinary y ∧
  x.length ≥ 1 ∧ y.length = x.length + 1 ∧
  ∀ u, 1 ≤ u -> u ≤ x.length ->
    aacf x u + aacf y u = 1 ∨ aacf x u + aacf y u = -1

/-- Gap-2 zero-correlation binary pair of lengths `(m, m + 2)` with `m >= 1`
    and `R_x(u) + R_y(u) = 0` for all `1 <= u <= m`. -/
def IsGap2Pair (x y : List Int) : Prop :=
  IsBinary x ∧ IsBinary y ∧
  x.length ≥ 1 ∧ y.length = x.length + 2 ∧
  ∀ u, 1 ≤ u -> u ≤ x.length -> aacf x u + aacf y u = 0

/-- Single-defect equal-length even almost-complementary binary pair (KLT Def. 1.5(iii) / Q4.6):
    even length `M >= 2`, defect lag `1 <= d < M`, defect sign `e in {-1, +1}`,
    with `R_P(d) + R_Q(d) = 2 * e` and `R_P(u) + R_Q(u) = 0` for all `1 <= u < M`, `u != d`. -/
def IsSingleDefectEvenACP (P Q : List Int) (d : Nat) (e : Int) : Prop :=
  IsBinary P ∧ IsBinary Q ∧
  P.length ≥ 2 ∧ P.length % 2 = 0 ∧ Q.length = P.length ∧
  1 ≤ d ∧ d < P.length ∧ (e = 1 ∨ e = -1) ∧
  aacf P d + aacf Q d = 2 * e ∧
  ∀ u, 1 ≤ u -> u < P.length -> u ≠ d -> aacf P u + aacf Q u = 0

/-- Z-optimal odd-length Type-II OB-ZCP (Gu et al. Def. 6, `N = 2m + 1`, `Z = m + 1`). -/
def IsZOptimalTypeIIOBZCP (A B : List Int) : Prop :=
  IsBinary A ∧ IsBinary B ∧
  ∃ m : Nat, m ≥ 1 ∧
    A.length = 2 * m + 1 ∧ B.length = 2 * m + 1 ∧
    ∀ u, m + 1 ≤ u -> u ≤ 2 * m -> aacf A u + aacf B u = 0

/-- Optimal odd-length Type-II OB-ZCP (Gu et al. Def. 7, `N = 2m + 1`, `Z = m + 1`). -/
def IsOptimalTypeIIOBZCP (A B : List Int) : Prop :=
  IsBinary A ∧ IsBinary B ∧
  ∃ m : Nat, m ≥ 1 ∧
    A.length = 2 * m + 1 ∧ B.length = 2 * m + 1 ∧
    (∀ u, m + 1 ≤ u -> u ≤ 2 * m -> aacf A u + aacf B u = 0) ∧
    (∀ u, 1 ≤ u -> u ≤ m -> aacf A u + aacf B u = 2 ∨ aacf A u + aacf B u = -2)

/-- Binary Periodic Golay Pair of even length `v >= 2`. -/
def IsPeriodicGolayPair (A B : List Int) : Prop :=
  IsBinary A ∧ IsBinary B ∧
  A.length ≥ 2 ∧ A.length % 2 = 0 ∧ B.length = A.length ∧
  ∀ u, 1 ≤ u -> u < A.length -> pacf A u + pacf B u = 0

/-- Direct concatenation split predicate: `A_i * B_i` is constant on `[0, m)` and opposite on `[m, 2m]`,
    or constant on `[0, m + 1)` and opposite on `[m + 1, 2m]`. -/
def IsDirectConcat (A B : List Int) (m : Nat) : Prop :=
  (∃ c : Int, (∀ i, i < m -> A.getD i 0 * B.getD i 0 = c) ∧
              (∀ i, m ≤ i -> i ≤ 2 * m -> A.getD i 0 * B.getD i 0 = -c)) ∨
  (∃ c : Int, (∀ i, i ≤ m -> A.getD i 0 * B.getD i 0 = c) ∧
              (∀ i, m + 1 ≤ i -> i ≤ 2 * m -> A.getD i 0 * B.getD i 0 = -c))

/-- AACF-symmetry concatenation equivalence: either `(A, B)` or `(A, B.reverse)` has a direct split. -/
def IsSymConcat (A B : List Int) (m : Nat) : Prop :=
  IsDirectConcat A B m ∨ IsDirectConcat A B.reverse m

-- ============================================================================
-- Helper indexing lemmas (pure Init)
-- ============================================================================

theorem getD_eq_getElem {xs : List Int} {i : Nat} (hi : i < xs.length) :
    xs.getD i 0 = xs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem getD_eq_zero_of_ge {xs : List Int} {i : Nat} (hi : xs.length ≤ i) :
    xs.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

theorem getD_append_left {p q : List Int} {i : Nat} (hi : i < p.length) :
    (p ++ q).getD i 0 = p.getD i 0 := by
  rw [getD_eq_getElem (by simp; omega), getD_eq_getElem hi, List.getElem_append_left hi]

theorem getD_append_right {p q : List Int} {i : Nat} (hi : p.length ≤ i) :
    (p ++ q).getD i 0 = q.getD (i - p.length) 0 := by
  by_cases hlt : i < (p ++ q).length
  · have hi2 : i - p.length < q.length := by simp at hlt; omega
    rw [getD_eq_getElem hlt, getD_eq_getElem hi2, List.getElem_append_right hi]
  · have hge2 : q.length ≤ i - p.length := by simp at hlt; omega
    rw [getD_eq_zero_of_ge (by omega), getD_eq_zero_of_ge hge2]

theorem eq_dropLast_append_last {xs : List Int} (hne : xs.length ≥ 1) :
    xs = xs.dropLast ++ [xs.getD (xs.length - 1) 0] := by
  induction xs with
  | nil => simp at hne
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hne' : (y :: ys).length ≥ 1 := by simp
      have hstep := ih hne'
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y ys), List.cons_append,
                 List.length_cons, Nat.add_sub_cancel]
      have hlast : (x :: y :: ys).getD (ys.length + 1) 0 = (y :: ys).getD ((y :: ys).length - 1) 0 := by
        simp [List.length_cons]
      rw [hlast]
      congr 1

-- ============================================================================
-- Basic IsBinary & negSeq lemmas
-- ============================================================================

theorem isBinary_nil : IsBinary [] := by
  intro x hx; cases hx

theorem isBinary_cons {a : Int} {xs : List Int} (ha : a = 1 ∨ a = -1) (hxs : IsBinary xs) :
    IsBinary (a :: xs) := by
  intro x hx
  cases hx with
  | head => exact ha
  | tail _ h => exact hxs x h

theorem isBinary_append {xs ys : List Int} (hx : IsBinary xs) (hy : IsBinary ys) :
    IsBinary (xs ++ ys) := by
  intro x h
  rcases List.mem_append.mp h with h1 | h2
  · exact hx x h1
  · exact hy x h2

theorem isBinary_negSeq {xs : List Int} (hx : IsBinary xs) : IsBinary (negSeq xs) := by
  intro x h
  unfold negSeq at h
  rcases List.mem_map.mp h with ⟨y, hy, rfl⟩
  rcases hx y hy with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem isBinary_drop {xs : List Int} (hx : IsBinary xs) (n : Nat) : IsBinary (xs.drop n) := by
  intro x h
  exact hx x (List.mem_of_mem_drop h)

theorem isBinary_take {xs : List Int} (hx : IsBinary xs) (n : Nat) : IsBinary (xs.take n) := by
  intro x h
  exact hx x (List.mem_of_mem_take h)

theorem isBinary_dropLast {xs : List Int} (hx : IsBinary xs) : IsBinary xs.dropLast := by
  rw [List.dropLast_eq_take]
  exact isBinary_take hx (xs.length - 1)

theorem isBinary_interleave {a b : List Int} (ha : IsBinary a) (hb : IsBinary b) :
    IsBinary (interleave a b) := by
  induction a generalizing b with
  | nil => exact isBinary_nil
  | cons x xs ih =>
    cases b with
    | nil => exact isBinary_nil
    | cons y ys =>
      simp only [interleave]
      apply isBinary_cons (ha x (List.mem_cons_self ..))
      apply isBinary_cons (hb y (List.mem_cons_self ..))
      exact ih (fun z hz => ha z (List.mem_cons_of_mem _ hz))
               (fun z hz => hb z (List.mem_cons_of_mem _ hz))

theorem isBinary_getD {xs : List Int} (hx : IsBinary xs) {i : Nat} (hi : i < xs.length) :
    xs.getD i 0 = 1 ∨ xs.getD i 0 = -1 := by
  rw [getD_eq_getElem hi]
  exact hx _ (List.getElem_mem hi)

theorem pm_mul_pm {a b : Int} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem pm_neg {a : Int} (ha : a = 1 ∨ a = -1) : -a = 1 ∨ -a = -1 := by
  rcases ha with rfl | rfl <;> decide

theorem negSeq_length (xs : List Int) : (negSeq xs).length = xs.length := by
  simp [negSeq]

theorem negSeq_nil : negSeq [] = [] := rfl

theorem negSeq_cons (x : Int) (xs : List Int) : negSeq (x :: xs) = (-x) :: negSeq xs := rfl

theorem negSeq_append (xs ys : List Int) : negSeq (xs ++ ys) = negSeq xs ++ negSeq ys := by
  simp [negSeq]

theorem negSeq_drop (xs : List Int) (n : Nat) : (negSeq xs).drop n = negSeq (xs.drop n) := by
  simp [negSeq, List.map_drop]

theorem negSeq_take (xs : List Int) (n : Nat) : (negSeq xs).take n = negSeq (xs.take n) := by
  simp [negSeq, List.map_take]

theorem negSeq_getD (xs : List Int) (i : Nat) : (negSeq xs).getD i 0 = -(xs.getD i 0) := by
  by_cases hi : i < xs.length
  · have hi' : i < (negSeq xs).length := by rw [negSeq_length]; exact hi
    rw [getD_eq_getElem hi', getD_eq_getElem hi]
    simp [negSeq]
  · have hi' : (negSeq xs).length ≤ i := by rw [negSeq_length]; omega
    rw [getD_eq_zero_of_ge hi', getD_eq_zero_of_ge (by omega)]
    rfl

-- ============================================================================
-- Basic dotSum lemmas
-- ============================================================================

theorem dotSum_nil_left (ys : List Int) : dotSum [] ys = 0 := rfl

theorem dotSum_nil_right (xs : List Int) : dotSum xs [] = 0 := by
  cases xs <;> rfl

theorem dotSum_comm (xs ys : List Int) : dotSum xs ys = dotSum ys xs := by
  induction xs generalizing ys with
  | nil => simp [dotSum_nil_left, dotSum_nil_right]
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [dotSum, Int.mul_comm x y, ih]

theorem dotSum_neg_right (xs ys : List Int) : dotSum xs (negSeq ys) = -(dotSum xs ys) := by
  induction xs generalizing ys with
  | nil => simp [dotSum_nil_left]
  | cons x xs ih =>
    cases ys with
    | nil => simp [negSeq, dotSum_nil_right]
    | cons y ys =>
      simp only [negSeq_cons, dotSum, ih, Int.mul_neg]
      omega

theorem dotSum_neg_left (xs ys : List Int) : dotSum (negSeq xs) ys = -(dotSum xs ys) := by
  rw [dotSum_comm, dotSum_neg_right, dotSum_comm]

theorem dotSum_neg_neg (xs ys : List Int) : dotSum (negSeq xs) (negSeq ys) = dotSum xs ys := by
  rw [dotSum_neg_left, dotSum_neg_right]
  omega

theorem dotSum_append_eq_len {a b c d : List Int} (h : a.length = c.length) :
    dotSum (a ++ b) (c ++ d) = dotSum a c + dotSum b d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simp [dotSum]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases c with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, dotSum, ih h]
      omega

theorem dotSum_append_left_ge {a b c : List Int} (h : c.length ≤ a.length) :
    dotSum (a ++ b) c = dotSum a c := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simp [dotSum_nil_right]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases c with
    | nil => rfl
    | cons y ys =>
      simp only [List.length_cons] at h
      have h' : ys.length ≤ xs.length := by omega
      simp only [List.cons_append, dotSum, ih h']

theorem dotSum_append_right_ge {a b c : List Int} (h : a.length ≤ b.length) :
    dotSum a (b ++ c) = dotSum a b := by
  rw [dotSum_comm, dotSum_append_left_ge h, dotSum_comm]

theorem dotSum_append_left_le {a b c : List Int} (h : a.length ≤ c.length) :
    dotSum (a ++ b) c = dotSum a (c.take a.length) + dotSum b (c.drop a.length) := by
  have hc : c = c.take a.length ++ c.drop a.length := (List.take_append_drop a.length c).symm
  have hlen : a.length = (c.take a.length).length := by
    rw [List.length_take]; omega
  conv => lhs; rw [hc]
  exact dotSum_append_eq_len hlen

theorem dotSum_append_right_le {a b c : List Int} (h : b.length ≤ a.length) :
    dotSum a (b ++ c) = dotSum (a.take b.length) b + dotSum (a.drop b.length) c := by
  rw [dotSum_comm, dotSum_append_left_le h, dotSum_comm (a.take _), dotSum_comm (a.drop _)]

theorem dotSum_singleton_right (xs : List Int) (y : Int) :
    dotSum xs [y] = xs.getD 0 0 * y := by
  cases xs with
  | nil => simp [dotSum]
  | cons x xs => simp [dotSum]

theorem dotSum_append_singleton_right (xs ys : List Int) (y : Int) :
    dotSum xs (ys ++ [y]) =
      dotSum xs ys + if ys.length < xs.length then xs.getD ys.length 0 * y else 0 := by
  induction xs generalizing ys with
  | nil => simp [dotSum]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dotSum]
    | cons z zs =>
      simp only [List.cons_append, dotSum, ih, List.length_cons, List.getD_cons_succ]
      split
      · rename_i h
        have h' : zs.length + 1 < xs.length + 1 := by omega
        simp [h']; omega
      · rename_i h
        have h' : ¬ (zs.length + 1 < xs.length + 1) := by omega
        simp [h']

-- ============================================================================
-- Exact equivalence between dotSum/aacf/pacf and textbook sumRange formulas
-- ============================================================================

theorem sumRange_succ_shift (n : Nat) (f : Nat -> Int) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange] at ih ⊢
    omega

theorem sumRange_congr {n : Nat} {f g : Nat -> Int} (h : ∀ i, i < n -> f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_add (n : Nat) (f g : Nat -> Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_double (n : Nat) (f : Nat -> Int) :
    sumRange (2 * n) f = sumRange n (fun r => f (2 * r) + f (2 * r + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    simp only [sumRange, ih]
    omega

theorem sumRange_split (a b : Nat) (f : Nat -> Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]
    simp only [sumRange, ih]
    omega

theorem sumRange_zero_of {n : Nat} {f : Nat -> Int} (h : ∀ i, i < n -> f i = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih (fun i hi => h i (by omega)), h k (by omega)]
    rfl

theorem sumRange_single {n k : Nat} {f : Nat -> Int}
    (hk : k < n) (h : ∀ i, i < n -> i ≠ k -> f i = 0) :
    sumRange n f = f k := by
  have hsplit : n = k + (1 + (n - k - 1)) := by omega
  rw [hsplit, sumRange_split, sumRange_split]
  have h1 : sumRange k f = 0 := sumRange_zero_of (fun i hi => h i (by omega) (by omega))
  have h2 : sumRange 1 (fun i => f (k + i)) = f k := by simp [sumRange]
  have h3 : sumRange (n - k - 1) (fun i => f (k + (1 + i))) = 0 :=
    sumRange_zero_of (fun i hi => h (k + (1 + i)) (by omega) (by omega))
  rw [h1, h2, h3]; omega

theorem sumRange_reverse (n : Nat) (f : Nat -> Int) :
    sumRange n (fun i => f (n - 1 - i)) = sumRange n f := by
  induction n with
  | zero => rfl
  | succ r ihr =>
    rw [sumRange_succ_shift]
    simp only [sumRange, Nat.sub_zero, Nat.add_sub_cancel]
    have hcon : sumRange r (fun i => f (r - (i + 1))) = sumRange r (fun i => f (r - 1 - i)) :=
      sumRange_congr (fun i _ => by congr 1; omega)
    rw [hcon, ihr]
    omega

theorem dotSum_eq_sumRange (xs ys : List Int) :
    dotSum xs ys = sumRange (min xs.length ys.length) (fun i => xs.getD i 0 * ys.getD i 0) := by
  induction xs generalizing ys with
  | nil => simp [dotSum, sumRange]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dotSum, sumRange]
    | cons y ys =>
      have hmin : min (x :: xs).length (y :: ys).length = min xs.length ys.length + 1 := by
        simp [List.length_cons]
      rw [hmin, sumRange_succ_shift]
      simp only [dotSum, List.getD_cons_zero, List.getD_cons_succ]
      rw [ih ys]

theorem aacf_eq_sumRange (xs : List Int) (u : Nat) :
    aacf xs u = sumRange (xs.length - u) (fun i => xs.getD i 0 * xs.getD (i + u) 0) := by
  unfold aacf
  rw [dotSum_eq_sumRange]
  have hmin : min xs.length (xs.drop u).length = xs.length - u := by
    rw [List.length_drop]; omega
  rw [hmin]
  apply sumRange_congr
  intro i hi
  have h1 : i < (xs.drop u).length := by rw [List.length_drop]; omega
  have h2 : u + i < xs.length := by omega
  have h3 : i + u = u + i := by omega
  rw [h3, getD_eq_getElem h1, getD_eq_getElem h2, List.getElem_drop]

theorem aacf_neg (xs : List Int) (u : Nat) : aacf (negSeq xs) u = aacf xs u := by
  unfold aacf
  rw [negSeq_drop, dotSum_neg_neg]

theorem aacf_ge_len {xs : List Int} {u : Nat} (h : xs.length ≤ u) : aacf xs u = 0 := by
  unfold aacf
  rw [List.drop_eq_nil_of_le h, dotSum_nil_right]

theorem aacf_drop_one (xs : List Int) (u : Nat) (hu : 1 ≤ u) :
    aacf (xs.drop 1) u = aacf xs u - if u < xs.length then xs.getD 0 0 * xs.getD u 0 else 0 := by
  cases xs with
  | nil => simp [aacf, dotSum]
  | cons x xs =>
    have hdrop1 : (x :: xs).drop 1 = xs := rfl
    rw [hdrop1]
    have hdropu : (x :: xs).drop u = xs.drop (u - 1) := by
      cases u with
      | zero => omega
      | succ k => rfl
    unfold aacf
    rw [hdropu]
    cases hxs : xs.drop (u - 1) with
    | nil =>
      have hge : xs.length ≤ u - 1 := by
        have := congrArg List.length hxs
        simp [List.length_drop] at this
        omega
      have hge2 : xs.length ≤ u := by omega
      have hge3 : ¬ (u < (x :: xs).length) := by simp [List.length_cons]; omega
      simp only [hge3, ↓reduceIte, List.drop_eq_nil_of_le hge2, dotSum_nil_right]
      omega
    | cons y ys =>
      have hlt : u - 1 < xs.length := by
        have := congrArg List.length hxs
        simp [List.length_drop] at this
        omega
      have hlt2 : u < (x :: xs).length := by simp [List.length_cons]; omega
      have hy : y = (x :: xs).getD u 0 := by
        have h1 : (xs.drop (u - 1)).getD 0 0 = y := by rw [hxs]; rfl
        rw [← h1]
        have h2 : (xs.drop (u - 1)).getD 0 0 = xs.getD (u - 1) 0 := by
          rw [getD_eq_getElem (by rw [List.length_drop]; omega)]
          rw [getD_eq_getElem hlt]
          simp [List.getElem_drop]
        rw [h2]
        cases u with
        | zero => omega
        | succ k => simp
      have htail : ys = xs.drop u := by
        have : (xs.drop (u - 1)).drop 1 = xs.drop u := by
          rw [List.drop_drop]; congr 1; omega
        rw [← this, hxs]; rfl
      simp only [hlt2, ↓reduceIte, List.getD_cons_zero, dotSum, hy, htail]
      omega

theorem aacf_append_singleton (xs : List Int) (c : Int) (u : Nat) (hu : 1 ≤ u) :
    aacf (xs ++ [c]) u =
      aacf xs u + if u ≤ xs.length then xs.getD (xs.length - u) 0 * c else 0 := by
  unfold aacf
  by_cases hle : u ≤ xs.length
  · have hdrop : (xs ++ [c]).drop u = xs.drop u ++ [c] := by
      rw [List.drop_append_of_le_length hle]
    rw [hdrop]
    have hlen : (xs.drop u ++ [c]).length ≤ xs.length := by
      simp [List.length_drop]; omega
    rw [dotSum_append_left_ge hlen]
    rw [dotSum_append_singleton_right]
    have hdl : (xs.drop u).length = xs.length - u := List.length_drop
    have hlt : xs.length - u < xs.length := by omega
    rw [hdl]
    simp only [hlt, hle, ↓reduceIte]
  · have hdrop1 : xs.drop u = [] := List.drop_eq_nil_of_le (by omega)
    have hdrop2 : (xs ++ [c]).drop u = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp only [hle, ↓reduceIte, hdrop1, hdrop2, dotSum_nil_right]
    omega

theorem aacf_dropLast (xs : List Int) (u : Nat) (hu : 1 ≤ u) (hne : xs.length ≥ 1) :
    aacf xs.dropLast u =
      aacf xs u - if u < xs.length then xs.getD (xs.length - 1 - u) 0 * xs.getD (xs.length - 1) 0 else 0 := by
  have hsplit : xs = xs.dropLast ++ [xs.getD (xs.length - 1) 0] := eq_dropLast_append_last hne
  have hdl : xs.dropLast.length = xs.length - 1 := List.length_dropLast
  have h1 := aacf_append_singleton xs.dropLast (xs.getD (xs.length - 1) 0) u hu
  rw [← hsplit] at h1
  rw [hdl] at h1
  by_cases hlt : u < xs.length
  · have hle : u ≤ xs.length - 1 := by omega
    simp only [hle, ↓reduceIte] at h1
    simp only [hlt, ↓reduceIte]
    have hget : xs.dropLast.getD (xs.length - 1 - u) 0 = xs.getD (xs.length - 1 - u) 0 := by
      have hi1 : xs.length - 1 - u < xs.dropLast.length := by omega
      have hi2 : xs.length - 1 - u < xs.length := by omega
      rw [getD_eq_getElem hi1, getD_eq_getElem hi2]
      simp [List.dropLast_eq_take]
    rw [hget] at h1
    omega
  · have hle : ¬ (u ≤ xs.length - 1) := by omega
    simp only [hle, ↓reduceIte] at h1
    simp only [hlt, ↓reduceIte]
    omega

-- ============================================================================
-- Interleave & rotation lemmas (for PGP doubling, non-concat, obstructions)
-- ============================================================================

theorem interleave_length {a b : List Int} (h : a.length = b.length) :
    (interleave a b).length = 2 * a.length := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [interleave]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [interleave, List.length_cons, ih h]
      omega

theorem interleave_getD_even {p q : List Int} (h : p.length = q.length) (r : Nat) :
    (interleave p q).getD (2 * r) 0 = p.getD r 0 := by
  induction r generalizing p q with
  | zero =>
    cases p with
    | nil => cases q <;> simp [interleave] at h ⊢
    | cons x xs =>
      cases q with
      | nil => simp at h
      | cons y ys => simp [interleave]
  | succ r ih =>
    cases p with
    | nil => cases q <;> simp [interleave] at h ⊢
    | cons x xs =>
      cases q with
      | nil => simp at h
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
        rw [h2]
        simp only [interleave, List.getD_cons_succ]
        exact ih h

theorem interleave_getD_odd {p q : List Int} (h : p.length = q.length) (r : Nat) :
    (interleave p q).getD (2 * r + 1) 0 = q.getD r 0 := by
  induction r generalizing p q with
  | zero =>
    cases p with
    | nil => cases q <;> simp [interleave] at h ⊢
    | cons x xs =>
      cases q with
      | nil => simp at h
      | cons y ys => simp [interleave]
  | succ r ih =>
    cases p with
    | nil => cases q <;> simp [interleave] at h ⊢
    | cons x xs =>
      cases q with
      | nil => simp at h
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        have h2 : 2 * (r + 1) + 1 = (2 * r + 1 + 1) + 1 := by omega
        rw [h2]
        simp only [interleave, List.getD_cons_succ]
        exact ih h

theorem interleave_append {a1 a2 b1 b2 : List Int} (h : a1.length = b1.length) :
    interleave (a1 ++ a2) (b1 ++ b2) = interleave a1 b1 ++ interleave a2 b2 := by
  induction a1 generalizing b1 with
  | nil =>
    cases b1 with
    | nil => simp [interleave]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b1 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, interleave, ih h]

theorem interleave_take {a b : List Int} (h : a.length = b.length) (k : Nat) :
    (interleave a b).take (2 * k) = interleave (a.take k) (b.take k) := by
  induction k generalizing a b with
  | zero => simp [interleave]
  | succ k ih =>
    cases a with
    | nil =>
      cases b with
      | nil => simp [interleave]
      | cons _ _ => simp at h
    | cons x xs =>
      cases b with
      | nil => simp at h
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2]
        simp only [interleave, List.take_succ_cons]
        rw [ih h]

theorem interleave_drop {a b : List Int} (h : a.length = b.length) (k : Nat) :
    (interleave a b).drop (2 * k) = interleave (a.drop k) (b.drop k) := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    cases a with
    | nil =>
      cases b with
      | nil => simp [interleave]
      | cons _ _ => simp at h
    | cons x xs =>
      cases b with
      | nil => simp at h
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2]
        simp only [interleave, List.drop_succ_cons]
        rw [ih h]

theorem dotSum_interleave {a b c d : List Int} (h1 : a.length = b.length) (h2 : c.length = d.length) :
    dotSum (interleave a b) (interleave c d) = dotSum a c + dotSum b d := by
  induction a generalizing b c d with
  | nil =>
    cases b with
    | nil => simp [interleave, dotSum]
    | cons _ _ => simp at h1
  | cons x xs ih =>
    cases b with
    | nil => simp at h1
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h1
      cases c with
      | nil =>
        cases d with
        | nil => simp [interleave, dotSum]
        | cons _ _ => simp at h2
      | cons z zs =>
        cases d with
        | nil => simp at h2
        | cons w ws =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h2
          simp only [interleave, dotSum, ih h1 h2]
          omega

theorem rot_length (xs : List Int) (u : Nat) : (rot xs u).length = xs.length := by
  unfold rot
  split
  · rename_i h; simp [h]
  · simp [List.length_drop, List.length_take]; omega

theorem rot_negSeq (xs : List Int) (u : Nat) : rot (negSeq xs) u = negSeq (rot xs u) := by
  unfold rot
  rw [negSeq_length]
  split
  · simp [negSeq]
  · simp [negSeq_append, negSeq_drop, negSeq_take]

theorem interleave_shift (y : Int) (ys xs : List Int) (x : Int) (h : xs.length = ys.length) :
    y :: (interleave xs ys ++ [x]) = interleave (y :: ys) (xs ++ [x]) := by
  induction xs generalizing y ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [interleave, List.cons_append]
      congr 2
      exact ih b bs h

theorem rot_even_interleave {a b : List Int} (h : a.length = b.length) (t : Nat) :
    rot (interleave a b) (2 * t) = interleave (rot a t) (rot b t) := by
  by_cases ha : a.length = 0
  · cases a with
    | nil =>
      cases b with
      | nil => simp [interleave, rot]
      | cons _ _ => simp at h
    | cons _ _ => simp at ha
  · have hi : (interleave a b).length = 2 * a.length := interleave_length h
    have h2ne : 2 * a.length ≠ 0 := by omega
    have hmod : (2 * t) % (2 * a.length) = 2 * (t % a.length) := by
      rw [Nat.mul_mod_mul_left]
    unfold rot
    simp only [hi, h2ne, ha, ↓reduceIte, hmod, ← h]
    rw [interleave_drop h, interleave_take h]
    have hlen_drop : (a.drop (t % a.length)).length = (b.drop (t % a.length)).length := by
      simp [List.length_drop, h]
    rw [interleave_append hlen_drop]

theorem rot_getElem {ys : List Int} {w j : Nat} (hj : j < (rot ys w).length) :
    (rot ys w)[j] = ys[(j + w) % ys.length]'(Nat.mod_lt _ (by rw [rot_length] at hj; omega)) := by
  have hne : ys.length ≠ 0 := by rw [rot_length] at hj; omega
  have hj' : j < ys.length := by rw [rot_length] at hj; exact hj
  have hrot : rot ys w = ys.drop (w % ys.length) ++ ys.take (w % ys.length) := by
    unfold rot; simp only [hne, ↓reduceIte]
  have hk : w % ys.length < ys.length := Nat.mod_lt _ (by omega)
  have hj_rhs : j < (ys.drop (w % ys.length) ++ ys.take (w % ys.length)).length := by
    rw [← hrot]; exact hj
  have heq : (rot ys w)[j] = (ys.drop (w % ys.length) ++ ys.take (w % ys.length))[j]'hj_rhs := by
    congr 1
  rw [heq]
  have hmod_eq : (j + w) % ys.length = (j + w % ys.length) % ys.length := by
    rw [Nat.add_mod, Nat.add_mod j (w % ys.length), Nat.mod_mod]
  by_cases hsplit : j < (ys.drop (w % ys.length)).length
  · rw [List.getElem_append_left hsplit, List.getElem_drop]
    have hdrop_len : (ys.drop (w % ys.length)).length = ys.length - w % ys.length := List.length_drop
    have hlt_sum : j + w % ys.length < ys.length := by omega
    congr 1
    rw [hmod_eq, Nat.mod_eq_of_lt hlt_sum]
    omega
  · rw [List.getElem_append_right (by omega), List.getElem_take]
    have hdrop_len : (ys.drop (w % ys.length)).length = ys.length - w % ys.length := List.length_drop
    congr 1
    rw [hmod_eq]
    have hge : j + w % ys.length ≥ ys.length := by omega
    have hlt2 : j + w % ys.length - ys.length < ys.length := by omega
    have hsub : (j + w % ys.length) % ys.length = j + w % ys.length - ys.length := by
      have := Nat.add_sub_cancel' hge
      conv => lhs; rw [← this]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
    rw [hsub]; omega

theorem rot_add (xs : List Int) (u v : Nat) : rot (rot xs u) v = rot xs (u + v) := by
  by_cases h0 : xs.length = 0
  · cases xs with
    | nil => simp [rot]
    | cons _ _ => simp at h0
  · have hlen : (rot xs u).length = xs.length := rot_length xs u
    apply List.ext_getElem
    · rw [rot_length, rot_length, rot_length]
    · intro i hi1 hi2
      rw [rot_getElem hi1]
      have hidx_lt : (i + v) % (rot xs u).length < (rot xs u).length :=
        Nat.mod_lt _ (by rw [hlen]; omega)
      rw [rot_getElem hidx_lt, rot_getElem hi2]
      congr 1
      rw [hlen]
      have h1 : ((i + v) % xs.length + u) % xs.length = (i + v + u) % xs.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      congr 1; omega

theorem rot_one_interleave {a b : List Int} (h : a.length = b.length) (hne : a.length ≥ 1) :
    rot (interleave a b) 1 = interleave b (rot a 1) := by
  cases a with
  | nil => simp at hne
  | cons x xs =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have hlen : (interleave (x :: xs) (y :: ys)).length = 2 * (xs.length + 1) :=
        interleave_length (by simp [h])
      have hne1 : (interleave (x :: xs) (y :: ys)).length ≠ 0 := by omega
      have hmod1 : 1 % (interleave (x :: xs) (y :: ys)).length = 1 := by
        rw [hlen]; exact Nat.mod_eq_of_lt (by omega)
      unfold rot
      simp only [hne1, ↓reduceIte, hmod1]
      have hne2 : (x :: xs).length ≠ 0 := by simp
      simp only [hne2, ↓reduceIte]
      by_cases hxs : xs.length = 0
      · cases xs with
        | nil =>
          cases ys with
          | nil => simp [interleave]
          | cons _ _ => simp at h
        | cons _ _ => simp at hxs
      · have hmod2 : 1 % (x :: xs).length = 1 := by
          simp only [List.length_cons]; exact Nat.mod_eq_of_lt (by omega)
        rw [hmod2]
        simp only [interleave, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                   List.cons_append]
        exact interleave_shift y ys xs x h

theorem rot_odd_interleave {a b : List Int} (h : a.length = b.length) (hne : a.length ≥ 1) (t : Nat) :
    rot (interleave a b) (2 * t + 1) = interleave (rot b t) (rot a (t + 1)) := by
  rw [← rot_add, rot_even_interleave h t]
  have hlen : (rot a t).length = (rot b t).length := by rw [rot_length, rot_length, h]
  have hne' : (rot a t).length ≥ 1 := by rw [rot_length]; exact hne
  rw [rot_one_interleave hlen hne', rot_add]

theorem pacf_eq_sumRange (xs : List Int) (u : Nat) :
    pacf xs u = sumRange xs.length (fun i => xs.getD i 0 * xs.getD ((i + u) % xs.length) 0) := by
  by_cases h0 : xs.length = 0
  · cases xs with
    | nil => simp [pacf, dotSum, sumRange]
    | cons _ _ => simp at h0
  · unfold pacf
    rw [dotSum_eq_sumRange]
    have hmin : min xs.length (rot xs u).length = xs.length := by rw [rot_length]; omega
    rw [hmin]
    apply sumRange_congr
    intro i hi
    have hi_rot : i < (rot xs u).length := by rw [rot_length]; exact hi
    have hi_mod : (i + u) % xs.length < xs.length := Nat.mod_lt _ (by omega)
    rw [getD_eq_getElem hi_rot, getD_eq_getElem hi_mod, rot_getElem hi_rot]

end Zcp
