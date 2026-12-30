/-
  ZcpWitnesses.lean
  Pure Init-only Lean 4.36.0 kernel-reducible witness verifier (`by decide`, ZERO `native_decide`,
  ZERO `sorry`, standard axioms only):
    - Sound Bool checkers: `checkBinary`, `checkRange`, `checkSeed`, `checkGap2`, `checkGolay`
    - Machine-checked earlier-stage consolidated optimal Type-II OB-ZCPs (with explicit lengths):
        N = 55 (m = 27), N = 57 (m = 28), N = 59 (m = 29), N = 61 (m = 30)
    - Machine-checked ALL 7 brand-new open optimal Type-II OB-ZCPs (with explicit lengths):
        * N = 67  (m = 33, direct uneven seed)
        * N = 69  (m = 34, direct uneven seed)
        * N = 73  (m = 36, direct uneven seed)
        * N = 95  (m = 47, from gap-2 pair at m = 23 via `gap2_obzcp_4m_plus_3`)
        * N = 97  (m = 48, from gap-2 pair at m = 23 via `gap2_obzcp_4m_plus_5`)
        * N = 111 (m = 55, from gap-2 pair at m = 27 via `gap2_obzcp_4m_plus_3`)
        * N = 113 (m = 56, from gap-2 pair at m = 27 via `gap2_obzcp_4m_plus_5`)
    - Both KLT Q4.6 single-defect even almost-complementary pairs:
        * `even_acp48_valid` (M = 48, defect lag 24, defect sign +1)
        * `even_acp56_valid` (M = 56, defect lag 28, defect sign +1)
    - Concrete non-concatenation optimal Type-II OB-ZCP certificates:
        * `nonconcat_N9_certified`, `nonconcat_N17_certified` (plus branch)
        * `nonconcat_N7_certified`, `nonconcat_N15_certified` (minus branch)
-/

import ZcpCore
import ZcpTheorems

namespace Zcp

-- ============================================================================
-- Kernel-reducible Bool checkers + soundness proofs (ZERO native_decide)
-- ============================================================================

def checkBinary : List Int -> Bool
  | [] => true
  | x :: xs => (x == 1 || x == -1) && checkBinary xs

theorem checkBinary_sound : ∀ xs : List Int, checkBinary xs = true -> IsBinary xs := by
  intro xs
  induction xs with
  | nil => intro _; exact isBinary_nil
  | cons x xs ih =>
    intro h
    simp only [checkBinary, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact isBinary_cons h.1 (ih h.2)

/-- Check `p u = true` for all `u` in `[lo, lo + cnt - 1]`. -/
def checkRange (lo : Nat) : Nat -> (Nat -> Bool) -> Bool
  | 0, _ => true
  | cnt + 1, p => p lo && checkRange (lo + 1) cnt p

theorem checkRange_sound : ∀ (cnt lo : Nat) (p : Nat -> Bool),
    checkRange lo cnt p = true -> ∀ u, lo ≤ u -> u < lo + cnt -> p u = true := by
  intro cnt
  induction cnt with
  | zero => intro lo p _ u hu1 hu2; omega
  | succ k ih =>
    intro lo p h u hu1 hu2
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : u = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) p h.2 u (by omega) (by omega)

/-- Fast kernel-reducible checker for uneven almost-complementary seeds `(x, y)` of lengths `(m, m + 1)`. -/
def checkSeed (x y : List Int) : Bool :=
  checkBinary x && checkBinary y &&
  (x.length ≥ 1) && (y.length == x.length + 1) &&
  checkRange 1 x.length (fun u =>
    let v := aacf x u + aacf y u
    v == 1 || v == -1)

theorem checkSeed_sound (x y : List Int) (h : checkSeed x y = true) :
    IsUnevenAlmostComplementary x y := by
  unfold checkSeed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hbx, hby⟩, hlen1⟩, hlen2⟩, hr⟩
  refine ⟨checkBinary_sound x hbx, checkBinary_sound y hby, hlen1, hlen2, ?_⟩
  intro u hu1 hu2
  have hp := checkRange_sound x.length 1 _ hr u hu1 (by omega)
  simp only [Bool.or_eq_true, beq_iff_eq] at hp
  exact hp

/-- Fast kernel-reducible checker for gap-2 zero-correlation pairs `(x, y)` of lengths `(m, m + 2)`. -/
def checkGap2 (x y : List Int) : Bool :=
  checkBinary x && checkBinary y &&
  (x.length ≥ 1) && (y.length == x.length + 2) &&
  checkRange 1 x.length (fun u => aacf x u + aacf y u == 0)

theorem checkGap2_sound (x y : List Int) (h : checkGap2 x y = true) :
    IsGap2Pair x y := by
  unfold checkGap2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hbx, hby⟩, hlen1⟩, hlen2⟩, hr⟩
  refine ⟨checkBinary_sound x hbx, checkBinary_sound y hby, hlen1, hlen2, ?_⟩
  intro u hu1 hu2
  have hp := checkRange_sound x.length 1 _ hr u hu1 (by omega)
  simp only [beq_iff_eq] at hp
  exact hp

/-- Fast kernel-reducible checker for Golay complementary pairs `(a, b)` of equal length `L >= 1`. -/
def checkGolay (a b : List Int) : Bool :=
  checkBinary a && checkBinary b &&
  (a.length ≥ 1) && (b.length == a.length) &&
  checkRange 1 (a.length - 1) (fun u => aacf a u + aacf b u == 0)

theorem checkGolay_sound (a b : List Int) (h : checkGolay a b = true) :
    IsGolayPair a b := by
  unfold checkGolay at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hba, hbb⟩, hlen1⟩, hlen2⟩, hr⟩
  refine ⟨checkBinary_sound a hba, checkBinary_sound b hbb, hlen1, hlen2, ?_⟩
  intro u hu1 hu2
  have hp := checkRange_sound (a.length - 1) 1 _ hr u hu1 (by omega)
  simp only [beq_iff_eq] at hp
  exact hp

-- ============================================================================
-- Section 1: Earlier-Stage Consolidated Witnesses: N = 55, 57, 59, 61 (m = 27, 28, 29, 30)
-- ============================================================================

def seed27_x : List Int := [1, 1, -1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1]
def seed27_y : List Int := [1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, -1]

def seed28_x : List Int := [1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1]
def seed28_y : List Int := [1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1]

def seed29_x : List Int := [1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1]
def seed29_y : List Int := [1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1]

def seed30_x : List Int := [1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1]
def seed30_y : List Int := [1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1]

theorem seed27_valid : IsUnevenAlmostComplementary seed27_x seed27_y :=
  checkSeed_sound seed27_x seed27_y (by decide)

theorem obzcp55_valid :
    IsOptimalTypeIIOBZCP (seed27_x ++ seed27_y) (seed27_x ++ negSeq seed27_y) ∧
    (seed27_x ++ seed27_y).length = 55 :=
  ⟨concat_optimal_typeII_obzcp seed27_valid, by decide⟩

theorem seed28_valid : IsUnevenAlmostComplementary seed28_x seed28_y :=
  checkSeed_sound seed28_x seed28_y (by decide)

theorem obzcp57_valid :
    IsOptimalTypeIIOBZCP (seed28_x ++ seed28_y) (seed28_x ++ negSeq seed28_y) ∧
    (seed28_x ++ seed28_y).length = 57 :=
  ⟨concat_optimal_typeII_obzcp seed28_valid, by decide⟩

theorem seed29_valid : IsUnevenAlmostComplementary seed29_x seed29_y :=
  checkSeed_sound seed29_x seed29_y (by decide)

theorem obzcp59_valid :
    IsOptimalTypeIIOBZCP (seed29_x ++ seed29_y) (seed29_x ++ negSeq seed29_y) ∧
    (seed29_x ++ seed29_y).length = 59 :=
  ⟨concat_optimal_typeII_obzcp seed29_valid, by decide⟩

theorem seed30_valid : IsUnevenAlmostComplementary seed30_x seed30_y :=
  checkSeed_sound seed30_x seed30_y (by decide)

theorem obzcp61_valid :
    IsOptimalTypeIIOBZCP (seed30_x ++ seed30_y) (seed30_x ++ negSeq seed30_y) ∧
    (seed30_x ++ seed30_y).length = 61 :=
  ⟨concat_optimal_typeII_obzcp seed30_valid, by decide⟩

-- ============================================================================
-- Section 2: Direct-Seed Open Witnesses: N = 67, 69, 73 (m = 33, 34, 36)
-- ============================================================================

def seed33_x : List Int :=
  [1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1, -1]
def seed33_y : List Int :=
  [1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1]

def seed34_x : List Int :=
  [1, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1]
def seed34_y : List Int :=
  [1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1]

def seed36_x : List Int :=
  [1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1]
def seed36_y : List Int :=
  [1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1]

theorem seed33_valid : IsUnevenAlmostComplementary seed33_x seed33_y :=
  checkSeed_sound seed33_x seed33_y (by decide)

/-- Open optimal Type-II OB-ZCP of length N = 67 (m = 33, Z = 34). -/
theorem obzcp67_valid :
    IsOptimalTypeIIOBZCP (seed33_x ++ seed33_y) (seed33_x ++ negSeq seed33_y) ∧
    (seed33_x ++ seed33_y).length = 67 :=
  ⟨concat_optimal_typeII_obzcp seed33_valid, by decide⟩

theorem seed34_valid : IsUnevenAlmostComplementary seed34_x seed34_y :=
  checkSeed_sound seed34_x seed34_y (by decide)

/-- Open optimal Type-II OB-ZCP of length N = 69 (m = 34, Z = 35). -/
theorem obzcp69_valid :
    IsOptimalTypeIIOBZCP (seed34_x ++ seed34_y) (seed34_x ++ negSeq seed34_y) ∧
    (seed34_x ++ seed34_y).length = 69 :=
  ⟨concat_optimal_typeII_obzcp seed34_valid, by decide⟩

theorem seed36_valid : IsUnevenAlmostComplementary seed36_x seed36_y :=
  checkSeed_sound seed36_x seed36_y (by decide)

/-- Open optimal Type-II OB-ZCP of length N = 73 (m = 36, Z = 37). -/
theorem obzcp73_valid :
    IsOptimalTypeIIOBZCP (seed36_x ++ seed36_y) (seed36_x ++ negSeq seed36_y) ∧
    (seed36_x ++ seed36_y).length = 73 :=
  ⟨concat_optimal_typeII_obzcp seed36_valid, by decide⟩

-- ============================================================================
-- Section 3: Gap-2 Open Witnesses (N = 95, 97, 111, 113) & KLT Q4.6 Even ACPs (M = 48, 56)
-- ============================================================================

def gap2_23_x : List Int := [1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, -1]
def gap2_23_y : List Int := [1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1]

def gap2_27_x : List Int := [1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1]
def gap2_27_y : List Int := [1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1]

theorem gap2_23_valid : IsGap2Pair gap2_23_x gap2_23_y :=
  checkGap2_sound gap2_23_x gap2_23_y (by decide)

theorem gap2_27_valid : IsGap2Pair gap2_27_x gap2_27_y :=
  checkGap2_sound gap2_27_x gap2_27_y (by decide)

/-- Open optimal Type-II OB-ZCP of length N = 95 (m = 47, Z = 48). -/
theorem obzcp95_valid :
    IsOptimalTypeIIOBZCP
      ((gap2_23_x ++ gap2_23_y.dropLast) ++ (gap2_23_x ++ negSeq gap2_23_y))
      ((gap2_23_x ++ gap2_23_y.dropLast) ++ negSeq (gap2_23_x ++ negSeq gap2_23_y)) ∧
    ((gap2_23_x ++ gap2_23_y.dropLast) ++ (gap2_23_x ++ negSeq gap2_23_y)).length = 95 :=
  ⟨gap2_obzcp_4m_plus_3 gap2_23_valid, by decide⟩

/-- Open optimal Type-II OB-ZCP of length N = 111 (m = 55, Z = 56). -/
theorem obzcp111_valid :
    IsOptimalTypeIIOBZCP
      ((gap2_27_x ++ gap2_27_y.dropLast) ++ (gap2_27_x ++ negSeq gap2_27_y))
      ((gap2_27_x ++ gap2_27_y.dropLast) ++ negSeq (gap2_27_x ++ negSeq gap2_27_y)) ∧
    ((gap2_27_x ++ gap2_27_y.dropLast) ++ (gap2_27_x ++ negSeq gap2_27_y)).length = 111 :=
  ⟨gap2_obzcp_4m_plus_3 gap2_27_valid, by decide⟩

def acp48_P : List Int := gap2_23_x ++ gap2_23_y
def acp48_Q : List Int := gap2_23_x ++ negSeq gap2_23_y
def seed48_x : List Int := acp48_P
def seed48_y : List Int := acp48_Q ++ [-1]

def acp56_P : List Int := gap2_27_x ++ gap2_27_y
def acp56_Q : List Int := gap2_27_x ++ negSeq gap2_27_y
def seed56_x : List Int := acp56_P
def seed56_y : List Int := acp56_Q ++ [1]

/-- KLT Q4.6 even almost-complementary pair of length M = 48 with single defect at lag d = 24. -/
theorem even_acp48_valid :
    IsSingleDefectEvenACP acp48_P acp48_Q 24 1 ∧ acp48_P.length = 48 := by
  have h := gap2_to_single_defect_even_acp gap2_23_valid
  have hd : gap2_23_x.length + 1 = 24 := by decide
  have he : gap2_23_y.getD 0 0 * gap2_23_y.getD 24 0 = 1 := by decide
  rw [hd, he] at h
  exact ⟨h, by decide⟩

/-- KLT Q4.6 even almost-complementary pair of length M = 56 with single defect at lag d = 28. -/
theorem even_acp56_valid :
    IsSingleDefectEvenACP acp56_P acp56_Q 28 1 ∧ acp56_P.length = 56 := by
  have h := gap2_to_single_defect_even_acp gap2_27_valid
  have hd : gap2_27_x.length + 1 = 28 := by decide
  have he : gap2_27_y.getD 0 0 * gap2_27_y.getD 28 0 = 1 := by decide
  rw [hd, he] at h
  exact ⟨h, by decide⟩

/-- Open optimal Type-II OB-ZCP of length N = 97 (m = 48, Z = 49), via `gap2_obzcp_4m_plus_5`. -/
theorem obzcp97_valid :
    IsOptimalTypeIIOBZCP (seed48_x ++ seed48_y) (seed48_x ++ negSeq seed48_y) ∧
    (seed48_x ++ seed48_y).length = 97 := by
  have h := gap2_obzcp_4m_plus_5 gap2_23_valid
  have hs : gap2_23_y.getD 0 0 * gap2_23_y.getD 1 0 * gap2_23_y.getD (gap2_23_x.length + 1) 0 = -1 := by decide
  dsimp only at h
  rw [hs] at h
  exact ⟨h.1, by decide⟩

/-- Open optimal Type-II OB-ZCP of length N = 113 (m = 56, Z = 57), via `gap2_obzcp_4m_plus_5`. -/
theorem obzcp113_valid :
    IsOptimalTypeIIOBZCP (seed56_x ++ seed56_y) (seed56_x ++ negSeq seed56_y) ∧
    (seed56_x ++ seed56_y).length = 113 := by
  have h := gap2_obzcp_4m_plus_5 gap2_27_valid
  have hs : gap2_27_y.getD 0 0 * gap2_27_y.getD 1 0 * gap2_27_y.getD (gap2_27_x.length + 1) 0 = 1 := by decide
  dsimp only at h
  rw [hs] at h
  exact ⟨h.1, by decide⟩

-- ============================================================================
-- Section 4: Concrete Non-Concatenation Optimal Type-II OB-ZCP Certificates
-- ============================================================================

def g2_a : List Int := [1, 1]
def g2_b : List Int := [1, -1]
def g4_a : List Int := [1, 1, 1, -1]
def g4_b : List Int := [1, 1, -1, 1]

theorem g2_valid : IsGolayPair g2_a g2_b := checkGolay_sound g2_a g2_b (by decide)
theorem g4_valid : IsGolayPair g4_a g4_b := checkGolay_sound g4_a g4_b (by decide)

theorem nonconcat_N9_certified :
    IsOptimalTypeIIOBZCP (ncA4kp1 g2_a g2_b 1) (ncB4kp1 g2_a g2_b 1) ∧
    ¬ IsSymConcat (ncA4kp1 g2_a g2_b 1) (ncB4kp1 g2_a g2_b 1) 4 ∧
    (ncA4kp1 g2_a g2_b 1).length = 9 :=
  ⟨nonconcat_golay_4k_plus_1 g2_valid (Or.inl rfl),
   nonconcat_4k_plus_1_not_sym_concat g2_valid (by decide) (Or.inl rfl),
   by decide⟩

theorem nonconcat_N17_certified :
    IsOptimalTypeIIOBZCP (ncA4kp1 g4_a g4_b 1) (ncB4kp1 g4_a g4_b 1) ∧
    ¬ IsSymConcat (ncA4kp1 g4_a g4_b 1) (ncB4kp1 g4_a g4_b 1) 8 ∧
    (ncA4kp1 g4_a g4_b 1).length = 17 :=
  ⟨nonconcat_golay_4k_plus_1 g4_valid (Or.inl rfl),
   nonconcat_4k_plus_1_not_sym_concat g4_valid (by decide) (Or.inl rfl),
   by decide⟩

theorem nonconcat_N7_certified :
    IsOptimalTypeIIOBZCP (ncA4km1 g2_a g2_b) (ncB4km1 g2_a g2_b) ∧
    ¬ IsSymConcat (ncA4km1 g2_a g2_b) (ncB4km1 g2_a g2_b) 3 ∧
    (ncA4km1 g2_a g2_b).length = 7 :=
  ⟨nonconcat_golay_4k_minus_1 g2_valid (by decide),
   nonconcat_4k_minus_1_not_sym_concat g2_valid (by decide),
   by decide⟩

theorem nonconcat_N15_certified :
    IsOptimalTypeIIOBZCP (ncA4km1 g4_a g4_b) (ncB4km1 g4_a g4_b) ∧
    ¬ IsSymConcat (ncA4km1 g4_a g4_b) (ncB4km1 g4_a g4_b) 7 ∧
    (ncA4km1 g4_a g4_b).length = 15 :=
  ⟨nonconcat_golay_4k_minus_1 g4_valid (by decide),
   nonconcat_4k_minus_1_not_sym_concat g4_valid (by decide),
   by decide⟩

end Zcp
