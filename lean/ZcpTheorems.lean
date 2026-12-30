/-
  ZcpTheorems.lean
  Pure Init-only Lean 4.36.0 universal machine-checked theorems (ZERO sorry, ZERO native_decide):
    - Theorem 1: `concat_aacf_sum`, `concat_optimal_typeII_obzcp` (Gu et al. Thm 1 / KLT Q4.4 bridge)
    - Theorem 2: `golay_neighbor_left`, `golay_neighbor_right`, `golay_obzcp_left`, `golay_obzcp_right`
                 (KLT Prop. 4.5 / Gu et al. Thms 5-6)
    - Theorem 3: `pgp_doubling` (Periodic Golay Pair v -> 2v interleaving closure)
    - Theorem 4: `gap2_to_uneven`, `gap2_doubling`, `gap2_obzcp_4m_plus_3`
                 (gap-2 pair (m, m + 2) -> optimal OB-ZCP of length 4m + 3)
    - Theorem 5: `single_defect_extension`, `gap2_to_single_defect_even_acp`, `gap2_obzcp_4m_plus_5`
                 (KLT Q4.6 single-defect even ACP extension -> optimal OB-ZCP of length 2M + 1;
                  gap-2 pair (m, m + 2) -> single-defect even ACP (2m + 2) -> optimal OB-ZCP 4m + 5)
    - Theorem 6: `nonconcat_golay_4k_plus_1`, `nonconcat_golay_4k_minus_1`,
                 `nonconcat_4k_plus_1_not_sym_concat`, `nonconcat_4k_minus_1_not_sym_concat`
                 (both plus and minus non-concatenation optimal families + orbit exclusions)
    - Theorem 7: `chen_li_endpoint_3term_formula`, `chen_li_endpoint_zopt_and_bound`,
                 `zopt_antisymmetry` (Universal Anti-Symmetry Law mod 4)
-/

import ZcpCore

namespace Zcp

private theorem even_or_odd (u : Nat) : ∃ t : Nat, u = 2 * t ∨ u = 2 * t + 1 :=
  ⟨u / 2, by omega⟩

-- ============================================================================
-- THEOREM 1: Concatenation Bridge (Gu et al. Thm 1 / KLT Q4.4)
-- ============================================================================

/-- Exact universal autocorrelation identity for `(x ++ y, x ++ negSeq y)` for ALL sequences `x, y`
    and ALL shifts `u`. -/
theorem concat_aacf_sum (x y : List Int) (u : Nat) :
    aacf (x ++ y) u + aacf (x ++ negSeq y) u = 2 * (aacf x u + aacf y u) := by
  unfold aacf
  by_cases hle : u ≤ x.length
  · have hd1 : (x ++ y).drop u = x.drop u ++ y := List.drop_append_of_le_length hle
    have hd2 : (x ++ negSeq y).drop u = x.drop u ++ negSeq y := List.drop_append_of_le_length hle
    rw [hd1, hd2]
    have hsplit : ∀ (z : List Int),
        dotSum (x ++ z) (x.drop u ++ z) =
          dotSum x (x.drop u) + dotSum (x.drop (x.length - u)) (z.take u) + dotSum z (z.drop u) := by
      intro z
      have hlen_xu : (x.drop u).length = x.length - u := List.length_drop
      have hx_split : x = x.take (x.length - u) ++ x.drop (x.length - u) :=
        (List.take_append_drop (x.length - u) x).symm
      have hlen_take : (x.take (x.length - u)).length = (x.drop u).length := by
        rw [List.length_take, hlen_xu]; omega
      have h1 : x ++ z = x.take (x.length - u) ++ (x.drop (x.length - u) ++ z) := by
        conv => lhs; rw [hx_split]
        rw [List.append_assoc]
      rw [h1, dotSum_append_eq_len hlen_take]
      have hdx : (x.drop (x.length - u)).length = u := by rw [List.length_drop]; omega
      have h3 : dotSum (x.take (x.length - u)) (x.drop u) = dotSum x (x.drop u) := by
        conv => rhs; arg 1; rw [hx_split]
        exact (dotSum_append_left_ge (by rw [hlen_take]; omega)).symm
      by_cases huy : u ≤ z.length
      · have h2 : dotSum (x.drop (x.length - u) ++ z) z =
            dotSum (x.drop (x.length - u)) (z.take u) + dotSum z (z.drop u) := by
          have := dotSum_append_left_le (a := x.drop (x.length - u)) (b := z) (c := z) (by omega)
          rw [hdx] at this
          exact this
        rw [h2, h3]; omega
      · have hge : z.length ≤ u := by omega
        have htake : z.take u = z := List.take_of_length_le hge
        have hdrop : z.drop u = [] := List.drop_eq_nil_of_le hge
        have h2 : dotSum (x.drop (x.length - u) ++ z) z = dotSum (x.drop (x.length - u)) z :=
          dotSum_append_left_ge (by omega)
        rw [h2, h3, htake, hdrop, dotSum_nil_right]
        omega
    rw [hsplit y, hsplit (negSeq y)]
    rw [negSeq_take, negSeq_drop, dotSum_neg_right, dotSum_neg_neg]
    omega
  · have hnx : x.drop u = [] := List.drop_eq_nil_of_le (by omega)
    have hd1 : (x ++ y).drop u = y.drop (u - x.length) := by
      rw [List.drop_append, hnx, List.nil_append]
    have hd2 : (x ++ negSeq y).drop u = negSeq (y.drop (u - x.length)) := by
      rw [List.drop_append, hnx, List.nil_append, negSeq_drop]
    rw [hd1, hd2, hnx, dotSum_nil_right]
    by_cases huy : u ≤ y.length
    · have hle_d : x.length ≤ (y.drop (u - x.length)).length := by rw [List.length_drop]; omega
      have hle_dn : x.length ≤ (negSeq (y.drop (u - x.length))).length := by
        rw [negSeq_length]; exact hle_d
      rw [dotSum_append_left_le hle_d, dotSum_append_left_le hle_dn]
      rw [negSeq_take, negSeq_drop]
      have hdd : (y.drop (u - x.length)).drop x.length = y.drop u := by
        rw [List.drop_drop]; congr 1; omega
      rw [hdd, dotSum_neg_right, dotSum_neg_neg]
      omega
    · have hle_drop : (y.drop (u - x.length)).length ≤ x.length := by rw [List.length_drop]; omega
      have hle_drop_neg : (negSeq (y.drop (u - x.length))).length ≤ x.length := by
        rw [negSeq_length]; exact hle_drop
      have hny : y.drop u = [] := List.drop_eq_nil_of_le (by omega)
      rw [dotSum_append_left_ge hle_drop, dotSum_append_left_ge hle_drop_neg, dotSum_neg_right,
          hny, dotSum_nil_right]
      omega

/-- Theorem 1: Concatenation of ANY uneven almost-complementary pair `(x, y)` of lengths `(m, m + 1)`
    produces an optimal odd-length Type-II OB-ZCP `(x ++ y, x ++ negSeq y)` of length `2m + 1`. -/
theorem concat_optimal_typeII_obzcp {x y : List Int} (h : IsUnevenAlmostComplementary x y) :
    IsOptimalTypeIIOBZCP (x ++ y) (x ++ negSeq y) := by
  rcases h with ⟨hbx, hby, hm, hlen, hcond⟩
  refine ⟨isBinary_append hbx hby, isBinary_append hbx (isBinary_negSeq hby), x.length, hm, ?_, ?_, ?_, ?_⟩
  · simp [hlen]; omega
  · simp [negSeq_length, hlen]; omega
  · intro u hu1 hu2
    rw [concat_aacf_sum]
    rw [aacf_ge_len (by omega), aacf_ge_len (by omega)]
    rfl
  · intro u hu1 hu2
    rw [concat_aacf_sum]
    rcases hcond u hu1 hu2 with h1 | h2
    · left; omega
    · right; omega

-- ============================================================================
-- THEOREM 2: Golay Neighbor Infinite Families (KLT Prop. 4.5 / Gu et al. Thms 5-6)
-- ============================================================================

/-- Theorem 2a: Deleting the last bit of `a` in any Golay pair `(a, b)` of length `L >= 2`
    produces an uneven almost-complementary pair of lengths `(L - 1, L)`. -/
theorem golay_neighbor_left {a b : List Int} (hg : IsGolayPair a b) (hL : a.length ≥ 2) :
    IsUnevenAlmostComplementary a.dropLast b := by
  rcases hg with ⟨hba, hbb, _, hlen, hzero⟩
  refine ⟨isBinary_dropLast hba, hbb, ?_, ?_, ?_⟩
  · rw [List.length_dropLast]; omega
  · rw [List.length_dropLast]; omega
  · intro u hu1 hu2
    rw [List.length_dropLast] at hu2
    have hlt : u < a.length := by omega
    rw [aacf_dropLast a u hu1 (by omega)]
    simp only [hlt, ↓reduceIte]
    have hz := hzero u hu1 hlt
    have hterm : a.getD (a.length - 1 - u) 0 * a.getD (a.length - 1) 0 = 1 ∨
                 a.getD (a.length - 1 - u) 0 * a.getD (a.length - 1) 0 = -1 :=
      pm_mul_pm (isBinary_getD hba (by omega)) (isBinary_getD hba (by omega))
    rcases hterm with ht | ht
    · right; omega
    · left; omega

/-- Corollary 2a: Optimal Type-II OB-ZCP of length `2L - 1` from any Golay pair of length `L >= 2`. -/
theorem golay_obzcp_left {a b : List Int} (hg : IsGolayPair a b) (hL : a.length ≥ 2) :
    IsOptimalTypeIIOBZCP (a.dropLast ++ b) (a.dropLast ++ negSeq b) :=
  concat_optimal_typeII_obzcp (golay_neighbor_left hg hL)

/-- Theorem 2b: Appending any sign `s in {-1, +1}` to `b` in any Golay pair `(a, b)` of length `L >= 1`
    produces an uneven almost-complementary pair of lengths `(L, L + 1)`. -/
theorem golay_neighbor_right {a b : List Int} {s : Int} (hg : IsGolayPair a b) (hs : s = 1 ∨ s = -1) :
    IsUnevenAlmostComplementary a (b ++ [s]) := by
  rcases hg with ⟨hba, hbb, hL, hlen, hzero⟩
  refine ⟨hba, isBinary_append hbb (isBinary_cons hs isBinary_nil), hL, ?_, ?_⟩
  · simp [hlen]
  · intro u hu1 hu2
    rw [aacf_append_singleton b s u hu1]
    have hle : u ≤ b.length := by omega
    simp only [hle, ↓reduceIte]
    have hterm : b.getD (b.length - u) 0 * s = 1 ∨ b.getD (b.length - u) 0 * s = -1 :=
      pm_mul_pm (isBinary_getD hbb (by omega)) hs
    by_cases hlt : u < a.length
    · have hz := hzero u hu1 hlt
      rcases hterm with ht | ht
      · left; omega
      · right; omega
    · rw [aacf_ge_len (by omega), aacf_ge_len (by omega)]
      rcases hterm with ht | ht
      · left; omega
      · right; omega

/-- Corollary 2b: Optimal Type-II OB-ZCP of length `2L + 1` from any Golay pair of length `L >= 1`. -/
theorem golay_obzcp_right {a b : List Int} {s : Int} (hg : IsGolayPair a b) (hs : s = 1 ∨ s = -1) :
    IsOptimalTypeIIOBZCP (a ++ (b ++ [s])) (a ++ negSeq (b ++ [s])) :=
  concat_optimal_typeII_obzcp (golay_neighbor_right hg hs)

-- ============================================================================
-- THEOREM 3: Periodic Golay Pair Doubling (v -> 2v via interleaving)
-- ============================================================================

/-- Theorem 3: Interleaving `(A, B)` and `(A, -B)` maps ANY Periodic Golay Pair of length `v`
    to a Periodic Golay Pair of length `2v`. -/
theorem pgp_doubling {A B : List Int} (h : IsPeriodicGolayPair A B) :
    IsPeriodicGolayPair (interleave A B) (interleave A (negSeq B)) := by
  rcases h with ⟨hbA, hbB, hv, hev, hlen, hzero⟩
  have hv1 : A.length ≥ 1 := by omega
  have hlenNeg : A.length = (negSeq B).length := by rw [negSeq_length, hlen]
  refine ⟨isBinary_interleave hbA hbB, isBinary_interleave hbA (isBinary_negSeq hbB), ?_, ?_, ?_, ?_⟩
  · rw [interleave_length hlen.symm]; omega
  · rw [interleave_length hlen.symm]; omega
  · rw [interleave_length hlenNeg, interleave_length hlen.symm]
  · intro u hu1 hu2
    rw [interleave_length hlen.symm] at hu2
    unfold pacf
    rcases even_or_odd u with ⟨t, rfl | rfl⟩
    · -- Even shift u = 2 * t, with 1 <= t < A.length
      have ht1 : 1 ≤ t := by omega
      have ht2 : t < A.length := by omega
      rw [rot_even_interleave hlen.symm t, rot_even_interleave hlenNeg t]
      rw [dotSum_interleave hlen.symm (by rw [rot_length, rot_length, hlen])]
      rw [dotSum_interleave hlenNeg (by rw [rot_length, rot_length, hlenNeg])]
      rw [rot_negSeq, dotSum_neg_neg]
      have hz := hzero t ht1 ht2
      unfold pacf at hz
      omega
    · -- Odd shift u = 2 * t + 1: cross terms cancel identically
      rw [rot_odd_interleave hlen.symm hv1 t, rot_odd_interleave hlenNeg hv1 t]
      rw [dotSum_interleave hlen.symm (by rw [rot_length, rot_length, hlen])]
      rw [dotSum_interleave hlenNeg (by rw [rot_length, rot_length, hlenNeg])]
      rw [rot_negSeq, dotSum_neg_right, dotSum_neg_left]
      omega

-- ============================================================================
-- THEOREM 4: Gap-2 Zero-Correlation Doubling (m, m + 2) -> (2m + 1, 2m + 2) -> N = 4m + 3
-- ============================================================================

/-- Deleting the last bit of `y` in any gap-2 pair `(x, y)` of lengths `(m, m + 2)`
    yields an uneven almost-complementary pair of lengths `(m, m + 1)`. -/
theorem gap2_to_uneven {x y : List Int} (h : IsGap2Pair x y) :
    IsUnevenAlmostComplementary x y.dropLast := by
  rcases h with ⟨hbx, hby, hm, hlen, hzero⟩
  refine ⟨hbx, isBinary_dropLast hby, hm, ?_, ?_⟩
  · rw [List.length_dropLast]; omega
  · intro u hu1 hu2
    rw [aacf_dropLast y u hu1 (by omega)]
    have hlt : u < y.length := by omega
    simp only [hlt, ↓reduceIte]
    have hz := hzero u hu1 hu2
    have hterm : y.getD (y.length - 1 - u) 0 * y.getD (y.length - 1) 0 = 1 ∨
                 y.getD (y.length - 1 - u) 0 * y.getD (y.length - 1) 0 = -1 :=
      pm_mul_pm (isBinary_getD hby (by omega)) (isBinary_getD hby (by omega))
    rcases hterm with ht | ht
    · right; omega
    · left; omega

/-- Theorem 4: Any gap-2 pair `(x, y)` of lengths `(m, m + 2)` doubles
    to an uneven almost-complementary pair `(x ++ y.dropLast, x ++ negSeq y)` of lengths `(2m + 1, 2m + 2)`. -/
theorem gap2_doubling {x y : List Int} (h : IsGap2Pair x y) :
    IsUnevenAlmostComplementary (x ++ y.dropLast) (x ++ negSeq y) := by
  rcases h with ⟨hbx, hby, hm, hlen, hzero⟩
  have hdl_len : y.dropLast.length = x.length + 1 := by rw [List.length_dropLast]; omega
  have hsplit : y = y.dropLast ++ [y.getD (y.length - 1) 0] := eq_dropLast_append_last (by omega)
  have hneg_split : x ++ negSeq y = (x ++ negSeq y.dropLast) ++ [-(y.getD (y.length - 1) 0)] := by
    conv => lhs; rw [hsplit]
    rw [negSeq_append, negSeq_cons, negSeq_nil, List.append_assoc]
  refine ⟨isBinary_append hbx (isBinary_dropLast hby), isBinary_append hbx (isBinary_negSeq hby),
          ?_, ?_, ?_⟩
  · simp [hdl_len]; omega
  · simp [hdl_len, negSeq_length, hlen]; omega
  · intro u hu1 hu2
    simp only [List.length_append, hdl_len] at hu2
    rw [hneg_split, aacf_append_singleton (x ++ negSeq y.dropLast) (-(y.getD (y.length - 1) 0)) u hu1]
    have hq_len : (x ++ negSeq y.dropLast).length = 2 * x.length + 1 := by
      simp [negSeq_length, hdl_len]; omega
    have hle_q : u ≤ (x ++ negSeq y.dropLast).length := by omega
    simp only [hle_q, ↓reduceIte]
    have hconcat := concat_aacf_sum x y.dropLast u
    by_cases hum : u ≤ x.length
    · have hdrop_u := aacf_dropLast y u hu1 (by omega)
      have hlt_y : u < y.length := by omega
      simp only [hlt_y, ↓reduceIte] at hdrop_u
      have hz := hzero u hu1 hum
      have hidx_ge : x.length ≤ (x ++ negSeq y.dropLast).length - u := by omega
      have hidx_lt : (x ++ negSeq y.dropLast).length - u < (x ++ negSeq y.dropLast).length := by omega
      have hget : (x ++ negSeq y.dropLast).getD ((x ++ negSeq y.dropLast).length - u) 0 =
                  -(y.getD (y.length - 1 - u) 0) := by
        rw [getD_eq_getElem hidx_lt, List.getElem_append_right hidx_ge]
        have hi2 : (x ++ negSeq y.dropLast).length - u - x.length < (negSeq y.dropLast).length := by
          rw [negSeq_length, hdl_len]; omega
        rw [← getD_eq_getElem hi2, negSeq_getD]
        congr 1
        have hi3 : (x ++ negSeq y.dropLast).length - u - x.length = y.length - 1 - u := by omega
        rw [hi3]
        have hi4 : y.length - 1 - u < y.dropLast.length := by omega
        rw [getD_eq_getElem hi4, getD_eq_getElem (by omega)]
        simp [List.dropLast_eq_take]
      rw [hget]
      have hprod : (-(y.getD (y.length - 1 - u) 0)) * (-(y.getD (y.length - 1) 0)) =
                   y.getD (y.length - 1 - u) 0 * y.getD (y.length - 1) 0 := by
        rw [Int.neg_mul_neg]
      rw [hprod]
      have hterm : y.getD (y.length - 1 - u) 0 * y.getD (y.length - 1) 0 = 1 ∨
                   y.getD (y.length - 1 - u) 0 * y.getD (y.length - 1) 0 = -1 :=
        pm_mul_pm (isBinary_getD hby (by omega)) (isBinary_getD hby (by omega))
      rcases hterm with ht | ht
      · right; omega
      · left; omega
    · have hx0 : aacf x u = 0 := aacf_ge_len (by omega)
      have hy0 : aacf y.dropLast u = 0 := aacf_ge_len (by omega)
      have hbq : IsBinary (x ++ negSeq y.dropLast) :=
        isBinary_append hbx (isBinary_negSeq (isBinary_dropLast hby))
      have hterm : (x ++ negSeq y.dropLast).getD ((x ++ negSeq y.dropLast).length - u) 0 *
                     (-(y.getD (y.length - 1) 0)) = 1 ∨
                   (x ++ negSeq y.dropLast).getD ((x ++ negSeq y.dropLast).length - u) 0 *
                     (-(y.getD (y.length - 1) 0)) = -1 :=
        pm_mul_pm (isBinary_getD hbq (by omega)) (pm_neg (isBinary_getD hby (by omega)))
      rcases hterm with ht | ht
      · left; omega
      · right; omega

/-- Corollary 4: Any gap-2 pair of lengths `(m, m + 2)` produces an
    optimal odd-length Type-II OB-ZCP of length `4m + 3`. -/
theorem gap2_obzcp_4m_plus_3 {x y : List Int} (h : IsGap2Pair x y) :
    IsOptimalTypeIIOBZCP
      ((x ++ y.dropLast) ++ (x ++ negSeq y))
      ((x ++ y.dropLast) ++ negSeq (x ++ negSeq y)) :=
  concat_optimal_typeII_obzcp (gap2_doubling h)

-- ============================================================================
-- THEOREM 5 (NEW): Single-Defect Even ACP Extension & Gap-2 -> 4m + 5 Family
-- ============================================================================

/-- Theorem 5a (Universal Single-Defect Extension):
    For ANY equal-length binary pair `(P, Q)` of length `M >= 2` with `R_P(u) + R_Q(u) = 0` for
    all `1 <= u < M` except a single defect lag `u = d` where `R_P(d) + R_Q(d) = 2 * e` (`e in {-1, +1}`),
    appending `s = -e * Q[M - d]` to `Q` yields an uneven almost-complementary pair `(P, Q ++ [s])`
    of lengths `(M, M + 1)` and an optimal Type-II OB-ZCP of length `2M + 1`. -/
theorem single_defect_extension {P Q : List Int} {d : Nat} {e : Int}
    (h : IsSingleDefectEvenACP P Q d e) :
    let s := -e * Q.getD (P.length - d) 0
    IsUnevenAlmostComplementary P (Q ++ [s]) ∧
    IsOptimalTypeIIOBZCP (P ++ (Q ++ [s])) (P ++ negSeq (Q ++ [s])) ∧
    (P ++ (Q ++ [s])).length = 2 * P.length + 1 := by
  intro s
  rcases h with ⟨hbP, hbQ, hM, _hev, hlen, hd1, hd2, he, hdef, hzero⟩
  have hqd : Q.getD (P.length - d) 0 = 1 ∨ Q.getD (P.length - d) 0 = -1 :=
    isBinary_getD hbQ (by omega)
  have hs : s = 1 ∨ s = -1 := pm_mul_pm (pm_neg he) hqd
  have huneven : IsUnevenAlmostComplementary P (Q ++ [s]) := by
    refine ⟨hbP, isBinary_append hbQ (isBinary_cons hs isBinary_nil), by omega, by simp [hlen], ?_⟩
    intro u hu1 hu2
    rw [aacf_append_singleton Q s u hu1]
    have hle : u ≤ Q.length := by omega
    simp only [hle, ↓reduceIte]
    by_cases hud : u = d
    · subst hud
      have hprod : Q.getD (Q.length - u) 0 * s = -e := by
        rw [hlen]
        dsimp only [s]
        rcases he with rfl | rfl <;> rcases hqd with hq | hq <;> rw [hq] <;> decide
      rw [hprod]
      rcases he with rfl | rfl
      · left; omega
      · right; omega
    · have hterm : Q.getD (Q.length - u) 0 * s = 1 ∨ Q.getD (Q.length - u) 0 * s = -1 :=
        pm_mul_pm (isBinary_getD hbQ (by omega)) hs
      by_cases hlt : u < P.length
      · have hz := hzero u hu1 hlt hud
        rcases hterm with ht | ht
        · left; omega
        · right; omega
      · rw [aacf_ge_len (by omega), aacf_ge_len (by omega)]
        rcases hterm with ht | ht
        · left; omega
        · right; omega
  exact ⟨huneven, concat_optimal_typeII_obzcp huneven, by simp [hlen]; omega⟩

/-- Theorem 5b: Any gap-2 pair `(x, y)` of lengths `(m, m + 2)` yields a single-defect even
    almost-complementary pair `(x ++ y, x ++ negSeq y)` of length `2m + 2` with defect at `d = m + 1`
    and sign `e = y[0] * y[m + 1]`. -/
theorem gap2_to_single_defect_even_acp {x y : List Int} (h : IsGap2Pair x y) :
    IsSingleDefectEvenACP (x ++ y) (x ++ negSeq y) (x.length + 1)
      (y.getD 0 0 * y.getD (x.length + 1) 0) := by
  rcases h with ⟨hbx, hby, hm, hlen, hzero⟩
  have he : y.getD 0 0 * y.getD (x.length + 1) 0 = 1 ∨
            y.getD 0 0 * y.getD (x.length + 1) 0 = -1 :=
    pm_mul_pm (isBinary_getD hby (by omega)) (isBinary_getD hby (by omega))
  refine ⟨isBinary_append hbx hby, isBinary_append hbx (isBinary_negSeq hby),
          by simp [hlen]; omega, by simp [hlen]; omega, by simp [negSeq_length, hlen],
          by omega, by simp [hlen], he, ?_, ?_⟩
  · rw [concat_aacf_sum, aacf_ge_len (by omega)]
    rw [aacf_eq_sumRange y (x.length + 1)]
    have hsub : y.length - (x.length + 1) = 1 := by omega
    rw [hsub]
    simp [sumRange]
  · intro u hu1 hu2 hne
    rw [concat_aacf_sum]
    by_cases hum : u ≤ x.length
    · rw [hzero u hu1 hum]; rfl
    · rw [aacf_ge_len (by omega), aacf_ge_len (by omega)]; rfl

/-- Theorem 5c: Any gap-2 pair `(x, y)` of lengths `(m, m + 2)` produces an optimal Type-II OB-ZCP
    of length `4m + 5` via `gap2_to_single_defect_even_acp` and `single_defect_extension`. -/
theorem gap2_obzcp_4m_plus_5 {x y : List Int} (h : IsGap2Pair x y) :
    let P := x ++ y
    let s := y.getD 0 0 * y.getD 1 0 * y.getD (x.length + 1) 0
    let Qs := (x ++ negSeq y) ++ [s]
    IsOptimalTypeIIOBZCP (P ++ Qs) (P ++ negSeq Qs) ∧
    (P ++ Qs).length = 4 * x.length + 5 := by
  intro P s Qs
  have hacp := gap2_to_single_defect_even_acp h
  have hext := single_defect_extension hacp
  rcases h with ⟨_, hby, hm, hlen, _⟩
  have hs_eq : -(y.getD 0 0 * y.getD (x.length + 1) 0) *
                 (x ++ negSeq y).getD ((x ++ y).length - (x.length + 1)) 0 = s := by
    have hidx : (x ++ y).length - (x.length + 1) = x.length + 1 := by simp [hlen]; omega
    rw [hidx, getD_append_right (by omega)]
    have hsub : x.length + 1 - x.length = 1 := by omega
    rw [hsub, negSeq_getD]
    dsimp only [s]
    rcases isBinary_getD hby (i := 0) (by omega) with h0 | h0 <;>
    rcases isBinary_getD hby (i := 1) (by omega) with h1 | h1 <;>
    rcases isBinary_getD hby (i := x.length + 1) (by omega) with hm1 | hm1 <;>
    (rw [h0, h1, hm1]; decide)
  rw [hs_eq] at hext
  have hlenP : (x ++ y).length = 2 * x.length + 2 := by simp [hlen]; omega
  exact ⟨hext.2.1, by have hlenOut := hext.2.2; change (P ++ Qs).length = _ at hlenOut; omega⟩

-- ============================================================================
-- THEOREM 6: Non-Concatenation Optimal Type-II OB-ZCP Families (4k + 1 and 4k - 1)
-- ============================================================================

/-- Non-concatenation construction of length `4k + 1` from any Golay pair `(a, b)` of length `k`
    and middle bit `s in {-1, +1}`. -/
def ncA4kp1 (a b : List Int) (s : Int) : List Int :=
  interleave a a ++ [s] ++ interleave b (negSeq b)

def ncB4kp1 (a b : List Int) (s : Int) : List Int :=
  interleave a (negSeq a) ++ [s] ++ interleave b b

/-- Non-concatenation construction of length `4k - 1` from any Golay pair `(a, b)` of length `k`. -/
def ncA4km1 (a b : List Int) : List Int :=
  interleave a.dropLast a.dropLast ++ [a.getD (a.length - 1) 0] ++ interleave b (negSeq b)

def ncB4km1 (a b : List Int) : List Int :=
  interleave a.dropLast (negSeq a.dropLast) ++ [a.getD (a.length - 1) 0] ++ interleave b b

private theorem nc4kp1_getD_even_left {a b : List Int} {s : Int} {r : Nat} (hr : r < a.length) :
    (ncA4kp1 a b s).getD (2 * r) 0 = a.getD r 0 ∧
    (ncB4kp1 a b s).getD (2 * r) 0 = a.getD r 0 := by
  unfold ncA4kp1 ncB4kp1
  have hl1 : (interleave a a).length = 2 * a.length := interleave_length rfl
  have hl2 : (interleave a (negSeq a)).length = 2 * a.length := interleave_length (negSeq_length a).symm
  rw [List.append_assoc, List.append_assoc]
  rw [getD_append_left (by omega), getD_append_left (by omega)]
  exact ⟨interleave_getD_even rfl r, interleave_getD_even (negSeq_length a).symm r⟩

private theorem nc4kp1_getD_odd_left {a b : List Int} {s : Int} {r : Nat} (hr : r < a.length) :
    (ncA4kp1 a b s).getD (2 * r + 1) 0 = a.getD r 0 ∧
    (ncB4kp1 a b s).getD (2 * r + 1) 0 = -(a.getD r 0) := by
  unfold ncA4kp1 ncB4kp1
  have hl1 : (interleave a a).length = 2 * a.length := interleave_length rfl
  have hl2 : (interleave a (negSeq a)).length = 2 * a.length := interleave_length (negSeq_length a).symm
  rw [List.append_assoc, List.append_assoc]
  rw [getD_append_left (by omega), getD_append_left (by omega)]
  rw [interleave_getD_odd rfl r, interleave_getD_odd (negSeq_length a).symm r, negSeq_getD]
  exact ⟨rfl, rfl⟩

private theorem nc4kp1_getD_mid {a b : List Int} {s : Int} :
    (ncA4kp1 a b s).getD (2 * a.length) 0 = s ∧
    (ncB4kp1 a b s).getD (2 * a.length) 0 = s := by
  unfold ncA4kp1 ncB4kp1
  have hl1 : (interleave a a).length = 2 * a.length := interleave_length rfl
  have hl2 : (interleave a (negSeq a)).length = 2 * a.length := interleave_length (negSeq_length a).symm
  constructor
  · rw [List.append_assoc, getD_append_right (by omega), hl1, Nat.sub_self]; rfl
  · rw [List.append_assoc, getD_append_right (by omega), hl2, Nat.sub_self]; rfl

private theorem nc4kp1_getD_odd_right {a b : List Int} {s : Int} {r : Nat} (_hr : r < b.length) :
    (ncA4kp1 a b s).getD (2 * a.length + 1 + 2 * r) 0 = b.getD r 0 ∧
    (ncB4kp1 a b s).getD (2 * a.length + 1 + 2 * r) 0 = b.getD r 0 := by
  unfold ncA4kp1 ncB4kp1
  have hl1 : (interleave a a ++ [s]).length = 2 * a.length + 1 := by
    simp [interleave_length rfl]
  have hl2 : (interleave a (negSeq a) ++ [s]).length = 2 * a.length + 1 := by
    simp [interleave_length (negSeq_length a).symm]
  rw [getD_append_right (by omega), getD_append_right (by omega), hl1, hl2]
  have hsub : 2 * a.length + 1 + 2 * r - (2 * a.length + 1) = 2 * r := by omega
  rw [hsub]
  exact ⟨interleave_getD_even (negSeq_length b).symm r, interleave_getD_even rfl r⟩

private theorem nc4kp1_getD_even_right {a b : List Int} {s : Int} {r : Nat} (_hr : r < b.length) :
    (ncA4kp1 a b s).getD (2 * a.length + 2 + 2 * r) 0 = -(b.getD r 0) ∧
    (ncB4kp1 a b s).getD (2 * a.length + 2 + 2 * r) 0 = b.getD r 0 := by
  unfold ncA4kp1 ncB4kp1
  have hl1 : (interleave a a ++ [s]).length = 2 * a.length + 1 := by
    simp [interleave_length rfl]
  have hl2 : (interleave a (negSeq a) ++ [s]).length = 2 * a.length + 1 := by
    simp [interleave_length (negSeq_length a).symm]
  rw [getD_append_right (by omega), getD_append_right (by omega), hl1, hl2]
  have hsub : 2 * a.length + 2 + 2 * r - (2 * a.length + 1) = 2 * r + 1 := by omega
  rw [hsub, interleave_getD_odd (negSeq_length b).symm r, interleave_getD_odd rfl r, negSeq_getD]
  exact ⟨rfl, rfl⟩

/-- Exact autocorrelation sum formula for the `(ncA4kp1, ncB4kp1)` family at ALL even lags `2 * t`. -/
theorem nc4kp1_aacf_sum_even {a b : List Int} {s : Int} (t : Nat) (ht : 1 ≤ t) :
    aacf (ncA4kp1 a b s) (2 * t) + aacf (ncB4kp1 a b s) (2 * t) =
      4 * (aacf a t + aacf b t) +
        if t ≤ a.length then 2 * a.getD (a.length - t) 0 * s else 0 := by
  let A := ncA4kp1 a b s
  let B := ncB4kp1 a b s
  have hlenA : A.length = 2 * a.length + 1 + 2 * b.length := by
    simp [A, ncA4kp1, interleave_length rfl, interleave_length (negSeq_length b).symm]; omega
  have hlenB : B.length = 2 * a.length + 1 + 2 * b.length := by
    simp [B, ncB4kp1, interleave_length (negSeq_length a).symm, interleave_length rfl]; omega
  rw [aacf_eq_sumRange A (2 * t), aacf_eq_sumRange B (2 * t), hlenA, hlenB, ← sumRange_add]
  let f : Nat -> Int := fun i => A.getD i 0 * A.getD (i + 2 * t) 0 + B.getD i 0 * B.getD (i + 2 * t) 0
  change sumRange (2 * a.length + 1 + 2 * b.length - 2 * t) f = _
  have hf_even_left : ∀ r, r < a.length ->
      f (2 * r) =
        if r + t < a.length then 2 * (a.getD r 0 * a.getD (r + t) 0)
        else if r + t = a.length then 2 * (a.getD r 0 * s)
        else 0 := by
    intro r hr
    dsimp only [f]
    have h1 := nc4kp1_getD_even_left (a := a) (b := b) (s := s) hr
    rw [h1.1, h1.2]
    by_cases hlt : r + t < a.length
    · simp only [hlt, ↓reduceIte]
      have hidx : 2 * r + 2 * t = 2 * (r + t) := by omega
      rw [hidx]
      have h2 := nc4kp1_getD_even_left (a := a) (b := b) (s := s) hlt
      rw [h2.1, h2.2]; omega
    · by_cases heq : r + t = a.length
      · simp only [heq, ↓reduceIte]
        have hidx : 2 * r + 2 * t = 2 * a.length := by omega
        rw [hidx]
        have h2 := nc4kp1_getD_mid (a := a) (b := b) (s := s)
        rw [h2.1, h2.2]; omega
      · simp only [hlt, ↓reduceIte]
        have heq_f : ¬ (r + t = a.length) := by omega
        simp only [heq_f, ↓reduceIte]
        by_cases hrb : r + t - a.length - 1 < b.length
        · have hidx : 2 * r + 2 * t = 2 * a.length + 2 + 2 * (r + t - a.length - 1) := by omega
          rw [hidx]
          have h2 := nc4kp1_getD_even_right (a := a) (b := b) (s := s) hrb
          rw [h2.1, h2.2, Int.mul_neg]; omega
        · have hgeA : A.length ≤ 2 * r + 2 * t := by omega
          have hgeB : B.length ≤ 2 * r + 2 * t := by omega
          rw [getD_eq_zero_of_ge hgeA, getD_eq_zero_of_ge hgeB]; simp
  have hf_odd_left : ∀ r, r < a.length ->
      f (2 * r + 1) =
        if r + t < a.length then 2 * (a.getD r 0 * a.getD (r + t) 0) else 0 := by
    intro r hr
    dsimp only [f]
    have h1 := nc4kp1_getD_odd_left (a := a) (b := b) (s := s) hr
    rw [h1.1, h1.2]
    by_cases hlt : r + t < a.length
    · simp only [hlt, ↓reduceIte]
      have hidx : 2 * r + 1 + 2 * t = 2 * (r + t) + 1 := by omega
      rw [hidx]
      have h2 := nc4kp1_getD_odd_left (a := a) (b := b) (s := s) hlt
      rw [h2.1, h2.2, Int.neg_mul_neg]; omega
    · simp only [hlt, ↓reduceIte]
      by_cases hrb : r + t - a.length < b.length
      · have hidx : 2 * r + 1 + 2 * t = 2 * a.length + 1 + 2 * (r + t - a.length) := by omega
        rw [hidx]
        have h2 := nc4kp1_getD_odd_right (a := a) (b := b) (s := s) hrb
        rw [h2.1, h2.2, Int.neg_mul]; omega
      · have hgeA : A.length ≤ 2 * r + 1 + 2 * t := by omega
        have hgeB : B.length ≤ 2 * r + 1 + 2 * t := by omega
        rw [getD_eq_zero_of_ge hgeA, getD_eq_zero_of_ge hgeB]; simp
  have hf_mid : f (2 * a.length) = 0 := by
    dsimp only [f]
    have h1 := nc4kp1_getD_mid (a := a) (b := b) (s := s)
    rw [h1.1, h1.2]
    by_cases hrb : t - 1 < b.length
    · have hidx : 2 * a.length + 2 * t = 2 * a.length + 2 + 2 * (t - 1) := by omega
      rw [hidx]
      have h2 := nc4kp1_getD_even_right (a := a) (b := b) (s := s) hrb
      rw [h2.1, h2.2, Int.mul_neg]; omega
    · have hgeA : A.length ≤ 2 * a.length + 2 * t := by omega
      have hgeB : B.length ≤ 2 * a.length + 2 * t := by omega
      rw [getD_eq_zero_of_ge hgeA, getD_eq_zero_of_ge hgeB]; simp
  have hf_odd_right : ∀ r, r + t < b.length ->
      f (2 * a.length + 1 + 2 * r) = 2 * (b.getD r 0 * b.getD (r + t) 0) := by
    intro r hr
    dsimp only [f]
    have h1 := nc4kp1_getD_odd_right (a := a) (b := b) (s := s) (r := r) (by omega)
    have hidx : 2 * a.length + 1 + 2 * r + 2 * t = 2 * a.length + 1 + 2 * (r + t) := by omega
    rw [h1.1, h1.2, hidx]
    have h2 := nc4kp1_getD_odd_right (a := a) (b := b) (s := s) (r := r + t) hr
    rw [h2.1, h2.2]; omega
  have hf_even_right : ∀ r, r + t < b.length ->
      f (2 * a.length + 2 + 2 * r) = 2 * (b.getD r 0 * b.getD (r + t) 0) := by
    intro r hr
    dsimp only [f]
    have h1 := nc4kp1_getD_even_right (a := a) (b := b) (s := s) (r := r) (by omega)
    have hidx : 2 * a.length + 2 + 2 * r + 2 * t = 2 * a.length + 2 + 2 * (r + t) := by omega
    rw [h1.1, h1.2, hidx]
    have h2 := nc4kp1_getD_even_right (a := a) (b := b) (s := s) (r := r + t) hr
    rw [h2.1, h2.2, Int.neg_mul_neg]; omega
  have hf_oob : ∀ i, 2 * a.length + 1 + 2 * b.length - 2 * t ≤ i -> f i = 0 := by
    intro i hi
    dsimp only [f]
    have hgeA : A.length ≤ i + 2 * t := by omega
    have hgeB : B.length ≤ i + 2 * t := by omega
    rw [getD_eq_zero_of_ge hgeA, getD_eq_zero_of_ge hgeB]; simp
  have hext : sumRange (2 * a.length + 1 + 2 * b.length - 2 * t) f =
              sumRange (2 * a.length + 1 + 2 * b.length) f := by
    have hsp : 2 * a.length + 1 + 2 * b.length =
               (2 * a.length + 1 + 2 * b.length - 2 * t) +
               ((2 * a.length + 1 + 2 * b.length) - (2 * a.length + 1 + 2 * b.length - 2 * t)) := by omega
    conv => rhs; rw [hsp]
    rw [sumRange_split]
    have hz : sumRange ((2 * a.length + 1 + 2 * b.length) - (2 * a.length + 1 + 2 * b.length - 2 * t))
              (fun i => f ((2 * a.length + 1 + 2 * b.length - 2 * t) + i)) = 0 :=
      sumRange_zero_of (fun i _ => hf_oob _ (by omega))
    rw [hz]; omega
  rw [hext]
  rw [sumRange_split (2 * a.length + 1) (2 * b.length), sumRange_split (2 * a.length) 1]
  have hmid_sum : sumRange 1 (fun i => f (2 * a.length + i)) = 0 := by
    simp [sumRange, hf_mid]
  rw [hmid_sum]
  have hleft : sumRange (2 * a.length) f =
      4 * aacf a t + if t ≤ a.length then 2 * a.getD (a.length - t) 0 * s else 0 := by
    rw [sumRange_double, aacf_eq_sumRange]
    have h1 : sumRange a.length (fun r => f (2 * r) + f (2 * r + 1)) =
              sumRange a.length (fun r =>
                (if r + t < a.length then 4 * (a.getD r 0 * a.getD (r + t) 0) else 0) +
                (if r + t = a.length then 2 * (a.getD r 0 * s) else 0)) := by
      apply sumRange_congr
      intro r hr
      rw [hf_even_left r hr, hf_odd_left r hr]
      by_cases hlt : r + t < a.length
      · have hne : r + t ≠ a.length := by omega
        simp only [hlt, hne, ↓reduceIte]; omega
      · by_cases heq : r + t = a.length
        · simp only [heq, ↓reduceIte]; omega
        · simp only [hlt, ↓reduceIte]
          have heq_f : ¬ (r + t = a.length) := by omega
          simp only [heq_f, ↓reduceIte]
    rw [h1, sumRange_add]
    have hpart1 : sumRange a.length (fun r => if r + t < a.length then 4 * (a.getD r 0 * a.getD (r + t) 0) else 0) =
                  4 * sumRange (a.length - t) (fun r => a.getD r 0 * a.getD (r + t) 0) := by
      have hsp : a.length = (a.length - t) + (a.length - (a.length - t)) := by omega
      conv => lhs; arg 1; rw [hsp]
      rw [sumRange_split]
      have hz : sumRange (a.length - (a.length - t))
                  (fun i => if (a.length - t) + i + t < a.length then 4 * (a.getD ((a.length - t) + i) 0 * a.getD ((a.length - t) + i + t) 0) else 0) = 0 :=
        sumRange_zero_of (fun i _ => by simp only [show ¬ ((a.length - t) + i + t < a.length) by omega, ↓reduceIte])
      rw [hz]
      have hmul : ∀ n (g : Nat -> Int), sumRange n (fun r => 4 * g r) = 4 * sumRange n g := by
        intro n g; induction n with
        | zero => simp [sumRange]
        | succ k ih => simp only [sumRange, ih]; omega
      have hpos : sumRange (a.length - t) (fun r => if r + t < a.length then 4 * (a.getD r 0 * a.getD (r + t) 0) else 0) =
                  sumRange (a.length - t) (fun r => 4 * (a.getD r 0 * a.getD (r + t) 0)) :=
        sumRange_congr (fun r hr => by simp only [show r + t < a.length by omega, ↓reduceIte])
      rw [hpos, hmul]; omega
    have hpart2 : sumRange a.length (fun r => if r + t = a.length then 2 * (a.getD r 0 * s) else 0) =
                  if t ≤ a.length then 2 * a.getD (a.length - t) 0 * s else 0 := by
      by_cases htle : t ≤ a.length
      · simp only [htle, ↓reduceIte]
        have hsing := sumRange_single (n := a.length) (k := a.length - t)
          (f := fun r => if r + t = a.length then 2 * (a.getD r 0 * s) else 0)
          (by omega)
          (fun i hi hne => by simp only [show ¬ (i + t = a.length) by omega, ↓reduceIte])
        rw [hsing]
        simp only [show a.length - t + t = a.length by omega, ↓reduceIte]
        rw [Int.mul_assoc]
      · simp only [htle, ↓reduceIte]
        exact sumRange_zero_of (fun i _ => by simp only [show ¬ (i + t = a.length) by omega, ↓reduceIte])
    rw [hpart1, hpart2]
  have hright : sumRange (2 * b.length) (fun i => f (2 * a.length + 1 + i)) = 4 * aacf b t := by
    rw [sumRange_double, aacf_eq_sumRange]
    have h1 : sumRange b.length (fun r => f (2 * a.length + 1 + 2 * r) + f (2 * a.length + 1 + (2 * r + 1))) =
              sumRange b.length (fun r => if r + t < b.length then 4 * (b.getD r 0 * b.getD (r + t) 0) else 0) := by
      apply sumRange_congr
      intro r hr
      have hidx2 : 2 * a.length + 1 + (2 * r + 1) = 2 * a.length + 2 + 2 * r := by omega
      rw [hidx2]
      by_cases hlt : r + t < b.length
      · simp only [hlt, ↓reduceIte]
        rw [hf_odd_right r hlt, hf_even_right r hlt]; omega
      · simp only [hlt, ↓reduceIte]
        have h01 : f (2 * a.length + 1 + 2 * r) = 0 := hf_oob _ (by omega)
        have h02 : f (2 * a.length + 2 + 2 * r) = 0 := hf_oob _ (by omega)
        rw [h01, h02]; rfl
    rw [h1]
    have hsp : b.length = (b.length - t) + (b.length - (b.length - t)) := by omega
    conv => lhs; arg 1; rw [hsp]
    rw [sumRange_split]
    have hz : sumRange (b.length - (b.length - t))
                (fun i => if (b.length - t) + i + t < b.length then 4 * (b.getD ((b.length - t) + i) 0 * b.getD ((b.length - t) + i + t) 0) else 0) = 0 :=
      sumRange_zero_of (fun i _ => by simp only [show ¬ ((b.length - t) + i + t < b.length) by omega, ↓reduceIte])
    rw [hz]
    have hmul : ∀ n (g : Nat -> Int), sumRange n (fun r => 4 * g r) = 4 * sumRange n g := by
      intro n g; induction n with
      | zero => simp [sumRange]
      | succ k ih => simp only [sumRange, ih]; omega
    have hpos : sumRange (b.length - t) (fun r => if r + t < b.length then 4 * (b.getD r 0 * b.getD (r + t) 0) else 0) =
                sumRange (b.length - t) (fun r => 4 * (b.getD r 0 * b.getD (r + t) 0)) :=
      sumRange_congr (fun r hr => by simp only [show r + t < b.length by omega, ↓reduceIte])
    rw [hpos, hmul]; omega
  rw [hleft, hright]; omega

/-- Exact autocorrelation sum formula for `(ncA4kp1, ncB4kp1)` at ALL odd lags `2 * t + 1`. -/
theorem nc4kp1_aacf_sum_odd {a b : List Int} {s : Int} (t : Nat) :
    aacf (ncA4kp1 a b s) (2 * t + 1) + aacf (ncB4kp1 a b s) (2 * t + 1) =
      if t < b.length then 2 * s * b.getD t 0 else 0 := by
  let A := ncA4kp1 a b s
  let B := ncB4kp1 a b s
  have hlenA : A.length = 2 * a.length + 1 + 2 * b.length := by
    simp [A, ncA4kp1, interleave_length rfl, interleave_length (negSeq_length b).symm]; omega
  have hlenB : B.length = 2 * a.length + 1 + 2 * b.length := by
    simp [B, ncB4kp1, interleave_length (negSeq_length a).symm, interleave_length rfl]; omega
  rw [aacf_eq_sumRange A (2 * t + 1), aacf_eq_sumRange B (2 * t + 1), hlenA, hlenB, ← sumRange_add]
  let f : Nat -> Int := fun i => A.getD i 0 * A.getD (i + (2 * t + 1)) 0 + B.getD i 0 * B.getD (i + (2 * t + 1)) 0
  change sumRange (2 * a.length + 1 + 2 * b.length - (2 * t + 1)) f = _
  have hf_oob : ∀ i, 2 * a.length + 1 + 2 * b.length - (2 * t + 1) ≤ i -> f i = 0 := by
    intro i hi
    dsimp only [f]
    rw [getD_eq_zero_of_ge (xs := A) (i := i + (2 * t + 1)) (by rw [hlenA]; omega),
        getD_eq_zero_of_ge (xs := B) (i := i + (2 * t + 1)) (by rw [hlenB]; omega)]; simp
  have hext : sumRange (2 * a.length + 1 + 2 * b.length - (2 * t + 1)) f =
              sumRange (2 * a.length + 1 + 2 * b.length) f := by
    have hsp : 2 * a.length + 1 + 2 * b.length =
               (2 * a.length + 1 + 2 * b.length - (2 * t + 1)) +
               ((2 * a.length + 1 + 2 * b.length) - (2 * a.length + 1 + 2 * b.length - (2 * t + 1))) := by omega
    conv => rhs; rw [hsp]
    rw [sumRange_split]
    have hz : sumRange ((2 * a.length + 1 + 2 * b.length) - (2 * a.length + 1 + 2 * b.length - (2 * t + 1)))
              (fun i => f ((2 * a.length + 1 + 2 * b.length - (2 * t + 1)) + i)) = 0 :=
      sumRange_zero_of (fun i _ => hf_oob _ (by omega))
    rw [hz]; omega
  rw [hext]
  rw [sumRange_split (2 * a.length + 1) (2 * b.length), sumRange_split (2 * a.length) 1]
  have hleft : sumRange (2 * a.length) f = 0 := by
    rw [sumRange_double]
    apply sumRange_zero_of
    intro r hr
    dsimp only [f]
    have h1e := nc4kp1_getD_even_left (a := a) (b := b) (s := s) hr
    have h1o := nc4kp1_getD_odd_left (a := a) (b := b) (s := s) hr
    rw [h1e.1, h1e.2, h1o.1, h1o.2]
    by_cases hlt : r + t < a.length
    · have hidx1 : 2 * r + (2 * t + 1) = 2 * (r + t) + 1 := by omega
      rw [hidx1]
      have h2e := nc4kp1_getD_odd_left (a := a) (b := b) (s := s) hlt
      rw [h2e.1, h2e.2, Int.mul_neg]
      by_cases hlt2 : r + t + 1 < a.length
      · have hidx2 : 2 * r + 1 + (2 * t + 1) = 2 * (r + t + 1) := by omega
        rw [hidx2]
        have h2o := nc4kp1_getD_even_left (a := a) (b := b) (s := s) hlt2
        rw [h2o.1, h2o.2, Int.neg_mul]; omega
      · have hidx2 : 2 * r + 1 + (2 * t + 1) = 2 * a.length := by omega
        rw [hidx2]
        have h2o := nc4kp1_getD_mid (a := a) (b := b) (s := s)
        rw [h2o.1, h2o.2, Int.neg_mul]; omega
    · by_cases hrb : r + t - a.length < b.length
      · have hidx1 : 2 * r + (2 * t + 1) = 2 * a.length + 1 + 2 * (r + t - a.length) := by omega
        have hidx2 : 2 * r + 1 + (2 * t + 1) = 2 * a.length + 2 + 2 * (r + t - a.length) := by omega
        rw [hidx1, hidx2]
        have h2e := nc4kp1_getD_odd_right (a := a) (b := b) (s := s) hrb
        have h2o := nc4kp1_getD_even_right (a := a) (b := b) (s := s) hrb
        rw [h2e.1, h2e.2, h2o.1, h2o.2, Int.mul_neg, Int.neg_mul]; omega
      · have hge1A : A.length ≤ 2 * r + (2 * t + 1) := by omega
        have hge1B : B.length ≤ 2 * r + (2 * t + 1) := by omega
        have hge2A : A.length ≤ 2 * r + 1 + (2 * t + 1) := by omega
        have hge2B : B.length ≤ 2 * r + 1 + (2 * t + 1) := by omega
        rw [getD_eq_zero_of_ge hge1A, getD_eq_zero_of_ge hge1B,
            getD_eq_zero_of_ge hge2A, getD_eq_zero_of_ge hge2B]; simp
  have hright : sumRange (2 * b.length) (fun i => f (2 * a.length + 1 + i)) = 0 := by
    rw [sumRange_double]
    apply sumRange_zero_of
    intro r hr
    dsimp only [f]
    have h1o := nc4kp1_getD_odd_right (a := a) (b := b) (s := s) hr
    have h1e := nc4kp1_getD_even_right (a := a) (b := b) (s := s) hr
    have hidxA : 2 * a.length + 1 + (2 * r + 1) = 2 * a.length + 2 + 2 * r := by omega
    rw [hidxA, h1o.1, h1o.2, h1e.1, h1e.2]
    have hpart1 : b.getD r 0 * A.getD (2 * a.length + 1 + 2 * r + (2 * t + 1)) 0 +
                  b.getD r 0 * B.getD (2 * a.length + 1 + 2 * r + (2 * t + 1)) 0 = 0 := by
      by_cases hlt : r + t < b.length
      · have hidx : 2 * a.length + 1 + 2 * r + (2 * t + 1) = 2 * a.length + 2 + 2 * (r + t) := by omega
        rw [hidx]
        have h2 := nc4kp1_getD_even_right (a := a) (b := b) (s := s) hlt
        rw [h2.1, h2.2, Int.mul_neg]; omega
      · rw [getD_eq_zero_of_ge (xs := A) (i := 2 * a.length + 1 + 2 * r + (2 * t + 1)) (by rw [hlenA]; omega),
            getD_eq_zero_of_ge (xs := B) (i := 2 * a.length + 1 + 2 * r + (2 * t + 1)) (by rw [hlenB]; omega)]; simp
    have hpart2 : -(b.getD r 0) * A.getD (2 * a.length + 2 + 2 * r + (2 * t + 1)) 0 +
                  b.getD r 0 * B.getD (2 * a.length + 2 + 2 * r + (2 * t + 1)) 0 = 0 := by
      by_cases hlt : r + t + 1 < b.length
      · have hidx : 2 * a.length + 2 + 2 * r + (2 * t + 1) = 2 * a.length + 1 + 2 * (r + t + 1) := by omega
        rw [hidx]
        have h2 := nc4kp1_getD_odd_right (a := a) (b := b) (s := s) hlt
        rw [h2.1, h2.2, Int.neg_mul]; omega
      · rw [getD_eq_zero_of_ge (xs := A) (i := 2 * a.length + 2 + 2 * r + (2 * t + 1)) (by rw [hlenA]; omega),
            getD_eq_zero_of_ge (xs := B) (i := 2 * a.length + 2 + 2 * r + (2 * t + 1)) (by rw [hlenB]; omega)]; simp
    omega
  have hmid : sumRange 1 (fun i => f (2 * a.length + i)) = if t < b.length then 2 * s * b.getD t 0 else 0 := by
    simp only [sumRange, Nat.add_zero]
    dsimp only [f]
    have h1 := nc4kp1_getD_mid (a := a) (b := b) (s := s)
    rw [h1.1, h1.2]
    by_cases hlt : t < b.length
    · simp only [hlt, ↓reduceIte]
      have hidx : 2 * a.length + (2 * t + 1) = 2 * a.length + 1 + 2 * t := by omega
      rw [hidx]
      have h2 := nc4kp1_getD_odd_right (a := a) (b := b) (s := s) hlt
      rw [h2.1, h2.2]; rw [Int.mul_assoc]; omega
    · simp only [hlt, ↓reduceIte]
      rw [getD_eq_zero_of_ge (by rw [hlenA]; omega), getD_eq_zero_of_ge (by rw [hlenB]; omega)]; simp
  rw [hleft, hmid, hright]; omega

/-- Theorem 6a: For EVERY Golay pair `(a, b)` of length `k >= 1` and
    any `s in {-1, +1}`, `(ncA4kp1 a b s, ncB4kp1 a b s)` is an optimal Type-II OB-ZCP of length `4k + 1`. -/
theorem nonconcat_golay_4k_plus_1 {a b : List Int} {s : Int}
    (hg : IsGolayPair a b) (hs : s = 1 ∨ s = -1) :
    IsOptimalTypeIIOBZCP (ncA4kp1 a b s) (ncB4kp1 a b s) := by
  rcases hg with ⟨hba, hbb, hk, hlen, hzero⟩
  refine ⟨?_, ?_, 2 * a.length, by omega, ?_, ?_, ?_, ?_⟩
  · exact isBinary_append (isBinary_append (isBinary_interleave hba hba) (isBinary_cons hs isBinary_nil))
                          (isBinary_interleave hbb (isBinary_negSeq hbb))
  · exact isBinary_append (isBinary_append (isBinary_interleave hba (isBinary_negSeq hba)) (isBinary_cons hs isBinary_nil))
                          (isBinary_interleave hbb hbb)
  · simp [ncA4kp1, interleave_length rfl, interleave_length (negSeq_length b).symm, hlen]; omega
  · simp [ncB4kp1, interleave_length (negSeq_length a).symm, interleave_length rfl, hlen]; omega
  · intro u hu1 hu2
    rcases even_or_odd u with ⟨t, rfl | rfl⟩
    · rw [nc4kp1_aacf_sum_even t (by omega)]
      rw [aacf_ge_len (by omega), aacf_ge_len (by omega)]
      simp only [show ¬ (t ≤ a.length) by omega, ↓reduceIte]; rfl
    · rw [nc4kp1_aacf_sum_odd t]
      simp only [show ¬ (t < b.length) by omega, ↓reduceIte]
  · intro u hu1 hu2
    rcases even_or_odd u with ⟨t, rfl | rfl⟩
    · rw [nc4kp1_aacf_sum_even t (by omega)]
      have htle : t ≤ a.length := by omega
      simp only [htle, ↓reduceIte]
      have hsum0 : aacf a t + aacf b t = 0 := by
        by_cases hlt : t < a.length
        · exact hzero t (by omega) hlt
        · rw [aacf_ge_len (by omega), aacf_ge_len (by omega)]; rfl
      have hterm : a.getD (a.length - t) 0 * s = 1 ∨ a.getD (a.length - t) 0 * s = -1 :=
        pm_mul_pm (isBinary_getD hba (by omega)) hs
      rcases hterm with ht | ht
      · left; rw [Int.mul_assoc]; omega
      · right; rw [Int.mul_assoc]; omega
    · rw [nc4kp1_aacf_sum_odd t]
      have htlt : t < b.length := by omega
      simp only [htlt, ↓reduceIte]
      have hterm : s * b.getD t 0 = 1 ∨ s * b.getD t 0 = -1 :=
        pm_mul_pm hs (isBinary_getD hbb htlt)
      rcases hterm with ht | ht
      · left; rw [Int.mul_assoc]; omega
      · right; rw [Int.mul_assoc]; omega

/-- Theorem 6b: For EVERY Golay pair `(a, b)` of length `k >= 2`,
    `(ncA4km1 a b, ncB4km1 a b)` is an optimal Type-II OB-ZCP of length `4k - 1`. -/
theorem nonconcat_golay_4k_minus_1 {a b : List Int}
    (hg : IsGolayPair a b) (hk : a.length ≥ 2) :
    IsOptimalTypeIIOBZCP (ncA4km1 a b) (ncB4km1 a b) := by
  rcases hg with ⟨hba, hbb, _, hlen, hzero⟩
  have hdl : a.dropLast.length = a.length - 1 := List.length_dropLast
  have hs : a.getD (a.length - 1) 0 = 1 ∨ a.getD (a.length - 1) 0 = -1 :=
    isBinary_getD hba (by omega)
  have hAeq : ncA4km1 a b = ncA4kp1 a.dropLast b (a.getD (a.length - 1) 0) := rfl
  have hBeq : ncB4km1 a b = ncB4kp1 a.dropLast b (a.getD (a.length - 1) 0) := rfl
  rw [hAeq, hBeq]
  refine ⟨?_, ?_, 2 * a.length - 1, by omega, ?_, ?_, ?_, ?_⟩
  · exact isBinary_append (isBinary_append (isBinary_interleave (isBinary_dropLast hba) (isBinary_dropLast hba))
                            (isBinary_cons hs isBinary_nil))
                          (isBinary_interleave hbb (isBinary_negSeq hbb))
  · exact isBinary_append (isBinary_append (isBinary_interleave (isBinary_dropLast hba) (isBinary_negSeq (isBinary_dropLast hba)))
                            (isBinary_cons hs isBinary_nil))
                          (isBinary_interleave hbb hbb)
  · simp [ncA4kp1, interleave_length rfl, interleave_length (negSeq_length b).symm, hdl, hlen]; omega
  · simp [ncB4kp1, interleave_length (negSeq_length a.dropLast).symm, interleave_length rfl, hdl, hlen]; omega
  · intro u hu1 hu2
    rcases even_or_odd u with ⟨t, rfl | rfl⟩
    · rw [nc4kp1_aacf_sum_even t (by omega)]
      rw [aacf_ge_len (by omega), aacf_ge_len (by omega)]
      simp only [show ¬ (t ≤ a.dropLast.length) by omega, ↓reduceIte]; rfl
    · rw [nc4kp1_aacf_sum_odd t]
      simp only [show ¬ (t < b.length) by omega, ↓reduceIte]
  · intro u hu1 hu2
    rcases even_or_odd u with ⟨t, rfl | rfl⟩
    · rw [nc4kp1_aacf_sum_even t (by omega)]
      have htle : t ≤ a.dropLast.length := by omega
      simp only [htle, ↓reduceIte]
      have hlt_a : t < a.length := by omega
      rw [aacf_dropLast a t (by omega) (by omega)]
      simp only [hlt_a, ↓reduceIte]
      have hz := hzero t (by omega) hlt_a
      have hget : a.dropLast.getD (a.dropLast.length - t) 0 = a.getD (a.length - 1 - t) 0 := by
        have hi1 : a.dropLast.length - t < a.dropLast.length := by omega
        have hi2 : a.length - 1 - t < a.length := by omega
        rw [getD_eq_getElem hi1, getD_eq_getElem hi2]
        simp [List.dropLast_eq_take]
      rw [hget]
      have hterm : a.getD (a.length - 1 - t) 0 * a.getD (a.length - 1) 0 = 1 ∨
                   a.getD (a.length - 1 - t) 0 * a.getD (a.length - 1) 0 = -1 :=
        pm_mul_pm (isBinary_getD hba (by omega)) hs
      rcases hterm with ht | ht
      · right; rw [Int.mul_assoc]; omega
      · left; rw [Int.mul_assoc]; omega
    · rw [nc4kp1_aacf_sum_odd t]
      have htlt : t < b.length := by omega
      simp only [htlt, ↓reduceIte]
      have hterm : a.getD (a.length - 1) 0 * b.getD t 0 = 1 ∨
                   a.getD (a.length - 1) 0 * b.getD t 0 = -1 :=
        pm_mul_pm hs (isBinary_getD hbb htlt)
      rcases hterm with ht | ht
      · left; rw [Int.mul_assoc]; omega
      · right; rw [Int.mul_assoc]; omega

/-- Theorem 6c (Orbit Exclusion, plus branch): For EVERY Golay pair `(a, b)` of length `k >= 2`
    and any `s in {-1, +1}`, `(ncA4kp1 a b s, ncB4kp1 a b s)` is NEVER AACF-equivalent to a
    concatenation pair (neither direct nor after reversing `B`). -/
theorem nonconcat_4k_plus_1_not_sym_concat {a b : List Int} {s : Int}
    (hg : IsGolayPair a b) (hk : a.length ≥ 2) (_hs : s = 1 ∨ s = -1) :
    ¬ IsSymConcat (ncA4kp1 a b s) (ncB4kp1 a b s) (2 * a.length) := by
  rcases hg with ⟨hba, hbb, _, hlen, hzero⟩
  let A := ncA4kp1 a b s
  let B := ncB4kp1 a b s
  have hlenB : B.length = 4 * a.length + 1 := by
    simp [B, ncB4kp1, interleave_length (negSeq_length a).symm, interleave_length rfl, hlen]; omega
  rintro (hdir | hrev)
  · have h0 := nc4kp1_getD_even_left (a := a) (b := b) (s := s) (r := 0) (by omega)
    have h1 := nc4kp1_getD_odd_left (a := a) (b := b) (s := s) (r := 0) (by omega)
    have ha0 : a.getD 0 0 * a.getD 0 0 = 1 := by
      rcases isBinary_getD hba (i := 0) (by omega) with h | h <;> rw [h] <;> decide
    have hp0 : A.getD 0 0 * B.getD 0 0 = 1 := by rw [h0.1, h0.2, ha0]
    have hp1 : A.getD 1 0 * B.getD 1 0 = -1 := by rw [h1.1, h1.2, Int.mul_neg, ha0]
    rcases hdir with ⟨c, hc, _⟩ | ⟨c, hc, _⟩
    · have e0 := hc 0 (by omega); have e1 := hc 1 (by omega); rw [hp0] at e0; rw [hp1] at e1; omega
    · have e0 := hc 0 (by omega); have e1 := hc 1 (by omega); rw [hp0] at e0; rw [hp1] at e1; omega
  · have hrev_getD : ∀ i, i < B.length -> B.reverse.getD i 0 = B.getD (B.length - 1 - i) 0 := by
      intro i hi
      have hi1 : i < B.reverse.length := by rw [List.length_reverse]; exact hi
      rw [getD_eq_getElem hi1, getD_eq_getElem (by omega), List.getElem_reverse]
    have hp0 : A.getD 0 0 * B.reverse.getD 0 0 = a.getD 0 0 * b.getD (a.length - 1) 0 := by
      have hA0 := nc4kp1_getD_even_left (a := a) (b := b) (s := s) (r := 0) (by omega)
      rw [hrev_getD 0 (by omega), hlenB]
      have hidx : 4 * a.length + 1 - 1 - 0 = 2 * a.length + 2 + 2 * (a.length - 1) := by omega
      rw [hidx]
      have hB0 := nc4kp1_getD_even_right (a := a) (b := b) (s := s) (r := a.length - 1) (by omega)
      rw [hA0.1, hB0.2]
    have hp2 : A.getD (2 * (a.length - 1)) 0 * B.reverse.getD (2 * (a.length - 1)) 0 =
               a.getD (a.length - 1) 0 * b.getD 0 0 := by
      have hA2 := nc4kp1_getD_even_left (a := a) (b := b) (s := s) (r := a.length - 1) (by omega)
      rw [hrev_getD (2 * (a.length - 1)) (by omega), hlenB]
      have hidx : 4 * a.length + 1 - 1 - 2 * (a.length - 1) = 2 * a.length + 2 + 2 * 0 := by omega
      rw [hidx]
      have hB2 := nc4kp1_getD_even_right (a := a) (b := b) (s := s) (r := 0) (by omega)
      rw [hA2.1, hB2.2]
    have heq_prod : a.getD 0 0 * b.getD (a.length - 1) 0 = a.getD (a.length - 1) 0 * b.getD 0 0 := by
      rcases hrev with ⟨c, hc, _⟩ | ⟨c, hc, _⟩
      · have e0 := hc 0 (by omega); have e2 := hc (2 * (a.length - 1)) (by omega)
        rw [hp0] at e0; rw [hp2] at e2; omega
      · have e0 := hc 0 (by omega); have e2 := hc (2 * (a.length - 1)) (by omega)
        rw [hp0] at e0; rw [hp2] at e2; omega
    have hz := hzero (a.length - 1) (by omega) (by omega)
    rw [aacf_eq_sumRange a (a.length - 1), aacf_eq_sumRange b (a.length - 1)] at hz
    have hsubA : a.length - (a.length - 1) = 1 := by omega
    have hsubB : b.length - (a.length - 1) = 1 := by omega
    rw [hsubA, hsubB] at hz
    simp only [sumRange, Nat.zero_add] at hz
    rcases isBinary_getD hba (i := 0) (by omega) with ha0 | ha0 <;>
    rcases isBinary_getD hba (i := a.length - 1) (by omega) with hak | hak <;>
    rcases isBinary_getD hbb (i := 0) (by omega) with hb0 | hb0 <;>
    rcases isBinary_getD hbb (i := a.length - 1) (by omega) with hbk | hbk <;>
    (rw [ha0, hak, hb0, hbk] at heq_prod hz; omega)

/-- Theorem 6d (Orbit Exclusion, minus branch): For EVERY Golay pair `(a, b)` of length `k >= 2`,
    `(ncA4km1 a b, ncB4km1 a b)` is NEVER AACF-equivalent to a concatenation pair
    (neither direct nor after reversing `B`). -/
theorem nonconcat_4k_minus_1_not_sym_concat {a b : List Int}
    (hg : IsGolayPair a b) (hk : a.length ≥ 2) :
    ¬ IsSymConcat (ncA4km1 a b) (ncB4km1 a b) (2 * a.length - 1) := by
  rcases hg with ⟨hba, hbb, _, hlen, hzero⟩
  have hdl : a.dropLast.length = a.length - 1 := List.length_dropLast
  let s := a.getD (a.length - 1) 0
  let A := ncA4kp1 a.dropLast b s
  let B := ncB4kp1 a.dropLast b s
  change ¬ IsSymConcat A B (2 * a.length - 1)
  have hlenB : B.length = 4 * a.length - 1 := by
    simp [B, ncB4kp1, interleave_length (negSeq_length a.dropLast).symm, interleave_length rfl, hdl, hlen]; omega
  have ha0_dl : a.dropLast.getD 0 0 = a.getD 0 0 := by
    rw [getD_eq_getElem (by omega), getD_eq_getElem (by omega)]
    simp [List.dropLast_eq_take]
  rintro (hdir | hrev)
  · have h0 := nc4kp1_getD_even_left (a := a.dropLast) (b := b) (s := s) (r := 0) (by omega)
    have h1 := nc4kp1_getD_odd_left (a := a.dropLast) (b := b) (s := s) (r := 0) (by omega)
    have ha0 : a.getD 0 0 * a.getD 0 0 = 1 := by
      rcases isBinary_getD hba (i := 0) (by omega) with h | h <;> rw [h] <;> decide
    have hp0 : A.getD 0 0 * B.getD 0 0 = 1 := by rw [h0.1, h0.2, ha0_dl, ha0]
    have hp1 : A.getD 1 0 * B.getD 1 0 = -1 := by rw [h1.1, h1.2, ha0_dl, Int.mul_neg, ha0]
    rcases hdir with ⟨c, hc, _⟩ | ⟨c, hc, _⟩
    · have e0 := hc 0 (by omega); have e1 := hc 1 (by omega); rw [hp0] at e0; rw [hp1] at e1; omega
    · have e0 := hc 0 (by omega); have e1 := hc 1 (by omega); rw [hp0] at e0; rw [hp1] at e1; omega
  · have hrev_getD : ∀ i, i < B.length -> B.reverse.getD i 0 = B.getD (B.length - 1 - i) 0 := by
      intro i hi
      have hi1 : i < B.reverse.length := by rw [List.length_reverse]; exact hi
      rw [getD_eq_getElem hi1, getD_eq_getElem (by omega), List.getElem_reverse]
    have hp0 : A.getD 0 0 * B.reverse.getD 0 0 = a.getD 0 0 * b.getD (a.length - 1) 0 := by
      have hA0 := nc4kp1_getD_even_left (a := a.dropLast) (b := b) (s := s) (r := 0) (by omega)
      rw [hrev_getD 0 (by omega), hlenB]
      have hidx : 4 * a.length - 1 - 1 - 0 = 2 * a.dropLast.length + 2 + 2 * (a.length - 1) := by omega
      rw [hidx]
      have hB0 := nc4kp1_getD_even_right (a := a.dropLast) (b := b) (s := s) (r := a.length - 1) (by omega)
      rw [hA0.1, ha0_dl, hB0.2]
    have hp2 : A.getD (2 * a.dropLast.length) 0 * B.reverse.getD (2 * a.dropLast.length) 0 =
               a.getD (a.length - 1) 0 * b.getD 0 0 := by
      have hA2 := nc4kp1_getD_mid (a := a.dropLast) (b := b) (s := s)
      rw [hrev_getD (2 * a.dropLast.length) (by omega), hlenB]
      have hidx : 4 * a.length - 1 - 1 - 2 * a.dropLast.length = 2 * a.dropLast.length + 2 + 2 * 0 := by omega
      rw [hidx]
      have hB2 := nc4kp1_getD_even_right (a := a.dropLast) (b := b) (s := s) (r := 0) (by omega)
      rw [hA2.1, hB2.2]
    have heq_prod : a.getD 0 0 * b.getD (a.length - 1) 0 = a.getD (a.length - 1) 0 * b.getD 0 0 := by
      rcases hrev with ⟨c, hc, _⟩ | ⟨c, hc, _⟩
      · have e0 := hc 0 (by omega); have e2 := hc (2 * a.dropLast.length) (by omega)
        rw [hp0] at e0; rw [hp2] at e2; omega
      · have e0 := hc 0 (by omega); have e2 := hc (2 * a.dropLast.length) (by omega)
        rw [hp0] at e0; rw [hp2] at e2; omega
    have hz := hzero (a.length - 1) (by omega) (by omega)
    rw [aacf_eq_sumRange a (a.length - 1), aacf_eq_sumRange b (a.length - 1)] at hz
    have hsubA : a.length - (a.length - 1) = 1 := by omega
    have hsubB : b.length - (a.length - 1) = 1 := by omega
    rw [hsubA, hsubB] at hz
    simp only [sumRange, Nat.zero_add] at hz
    rcases isBinary_getD hba (i := 0) (by omega) with ha0 | ha0 <;>
    rcases isBinary_getD hba (i := a.length - 1) (by omega) with hak | hak <;>
    rcases isBinary_getD hbb (i := 0) (by omega) with hb0 | hb0 <;>
    rcases isBinary_getD hbb (i := a.length - 1) (by omega) with hbk | hbk <;>
    (rw [ha0, hak, hb0, hbk] at heq_prod hz; omega)

-- ============================================================================
-- THEOREM 7: Chen & Li Endpoint 3-Term Formula & Universal Anti-Symmetry Law
-- ============================================================================

/-- Theorem 7a (Chen & Li Audit): Exact 3-term autocorrelation formula for deleting the first 2 bits
    of `a` and the first 1 bit of `b` from ANY Golay pair `(a, b)` of length `G >= 3`. -/
theorem chen_li_endpoint_3term_formula {a b : List Int}
    (hg : IsGolayPair a b) (hG : a.length ≥ 3) {u : Nat} (hu1 : 1 ≤ u) (hu2 : u ≤ a.length - 2) :
    aacf (a.drop 2) u + aacf (b.drop 1) u =
      -(a.getD 0 0 * a.getD u 0 + a.getD 1 0 * a.getD (u + 1) 0 + b.getD 0 0 * b.getD u 0) := by
  rcases hg with ⟨_, _, _, hlen, hzero⟩
  have hd2 : a.drop 2 = (a.drop 1).drop 1 := by rw [List.drop_drop]
  rw [hd2, aacf_drop_one (a.drop 1) u hu1, aacf_drop_one a u hu1, aacf_drop_one b u hu1]
  have h1 : u < (a.drop 1).length := by rw [List.length_drop]; omega
  have h2 : u < a.length := by omega
  have h3 : u < b.length := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  have hg0 : (a.drop 1).getD 0 0 = a.getD 1 0 := by
    rw [getD_eq_getElem (by rw [List.length_drop]; omega), getD_eq_getElem (by omega), List.getElem_drop]
  have hgu : (a.drop 1).getD u 0 = a.getD (u + 1) 0 := by
    rw [getD_eq_getElem (by rw [List.length_drop]; omega), getD_eq_getElem (by omega), List.getElem_drop]
    congr 1; omega
  rw [hg0, hgu]
  have hz := hzero u hu1 h2
  omega

/-- Theorem 7b (Chen & Li Audit): For ANY Golay pair `(a, b)` of length `G >= 3`, deleting 2 bits
    from `a` and 1 bit from `b` ALWAYS yields a Z-optimal Type-II OB-ZCP of length `2G - 3`
    whose out-of-zone sidelobes satisfy `|C(u)| in {2, 6}` (i.e., `C(u) in {-6, -2, +2, +6}`). -/
theorem chen_li_endpoint_zopt_and_bound {a b : List Int}
    (hg : IsGolayPair a b) (hG : a.length ≥ 3) :
    let A := a.drop 2 ++ b.drop 1
    let B := a.drop 2 ++ negSeq (b.drop 1)
    IsZOptimalTypeIIOBZCP A B ∧
    ∀ u, 1 ≤ u -> u ≤ a.length - 2 ->
      aacf A u + aacf B u = 2 ∨ aacf A u + aacf B u = -2 ∨
      aacf A u + aacf B u = 6 ∨ aacf A u + aacf B u = -6 := by
  intro A B
  rcases hg with ⟨hba, hbb, hG1, hlen, hzero⟩
  have hdl_a : (a.drop 2).length = a.length - 2 := List.length_drop
  have hdl_b : (b.drop 1).length = a.length - 1 := by rw [List.length_drop, hlen]
  have hg' : IsGolayPair a b := ⟨hba, hbb, hG1, hlen, hzero⟩
  constructor
  · refine ⟨isBinary_append (isBinary_drop hba 2) (isBinary_drop hbb 1),
            isBinary_append (isBinary_drop hba 2) (isBinary_negSeq (isBinary_drop hbb 1)),
            a.length - 2, by omega, ?_, ?_, ?_⟩
    · simp [A, hdl_a]; omega
    · simp [B, negSeq_length, hdl_a]; omega
    · intro u hu1 hu2
      rw [concat_aacf_sum]
      rw [aacf_ge_len (by omega), aacf_ge_len (by omega)]; rfl
  · intro u hu1 hu2
    rw [concat_aacf_sum]
    rw [chen_li_endpoint_3term_formula hg' hG hu1 hu2]
    rcases pm_mul_pm (isBinary_getD hba (i := 0) (by omega)) (isBinary_getD hba (i := u) (by omega)) with t1 | t1 <;>
    rcases pm_mul_pm (isBinary_getD hba (i := 1) (by omega)) (isBinary_getD hba (i := u + 1) (by omega)) with t2 | t2 <;>
    rcases pm_mul_pm (isBinary_getD hbb (i := 0) (by omega)) (isBinary_getD hbb (i := u) (by omega)) with t3 | t3 <;>
    (rw [t1, t2, t3]; decide)

private theorem sumRange_mod4_step {n : Nat} {f g : Nat -> Int}
    (h : ∀ i, i < n -> (f i - g i) % 4 = 0) :
    (sumRange n f - sumRange n g) % 4 = 0 := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

/-- Theorem 7c (Universal Anti-Symmetry Law, Gu et al. Lemma 1(1)):
    For EVERY Z-optimal Type-II OB-ZCP `(A, B)` of odd length `2m + 1`,
    `A[k] * A[2m - k] + B[k] * B[2m - k] = 0` for ALL `0 <= k < m`. -/
theorem zopt_antisymmetry {A B : List Int} {m : Nat}
    (hbA : IsBinary A) (hbB : IsBinary B)
    (hlenA : A.length = 2 * m + 1) (hlenB : B.length = 2 * m + 1)
    (hzcz : ∀ u, m + 1 ≤ u -> u ≤ 2 * m -> aacf A u + aacf B u = 0) :
    ∀ k, k < m -> A.getD k 0 * A.getD (2 * m - k) 0 + B.getD k 0 * B.getD (2 * m - k) 0 = 0 := by
  let e : Nat -> Int := fun i => if A.getD i 0 = B.getD i 0 then 0 else 1
  have hterm_mod4 : ∀ i j, i < 2 * m + 1 -> j < 2 * m + 1 ->
      ((A.getD i 0 * A.getD j 0 + B.getD i 0 * B.getD j 0) - 2 * (1 + e i + e j)) % 4 = 0 := by
    intro i j hi hj
    dsimp only [e]
    rcases isBinary_getD hbA (i := i) (by omega) with ha1 | ha1 <;>
    rcases isBinary_getD hbB (i := i) (by omega) with hb1 | hb1 <;>
    rcases isBinary_getD hbA (i := j) (by omega) with ha2 | ha2 <;>
    rcases isBinary_getD hbB (i := j) (by omega) with hb2 | hb2 <;>
    (rw [ha1, hb1, ha2, hb2]; decide)
  have he_odd : ∀ k, k < m -> (e k + e (2 * m - k)) % 2 = 1 := by
    have hstep : ∀ k, (∀ r, r < k -> r < m -> (e r + e (2 * m - r)) % 2 = 1) ->
        k < m -> (e k + e (2 * m - k)) % 2 = 1 := by
      intro k ih hkm
      have hz := hzcz (2 * m - k) (by omega) (by omega)
      rw [aacf_eq_sumRange A (2 * m - k), aacf_eq_sumRange B (2 * m - k), hlenA, hlenB, ← sumRange_add] at hz
      have hlen_sub : 2 * m + 1 - (2 * m - k) = k + 1 := by omega
      rw [hlen_sub] at hz
      have hmod := sumRange_mod4_step (n := k + 1)
        (f := fun i => A.getD i 0 * A.getD (i + (2 * m - k)) 0 + B.getD i 0 * B.getD (i + (2 * m - k)) 0)
        (g := fun i => 2 * (1 + e i + e (i + (2 * m - k))))
        (fun i hi => hterm_mod4 i (i + (2 * m - k)) (by omega) (by omega))
      rw [hz] at hmod
      have hrev_sum : sumRange (k + 1) (fun i => e (i + (2 * m - k))) =
                      sumRange (k + 1) (fun i => e (2 * m - i)) := by
        rw [← sumRange_reverse (k + 1) (fun i => e (2 * m - i))]
        apply sumRange_congr
        intro i hi
        congr 1; omega
      have hsum_eq : sumRange (k + 1) (fun i => 2 * (1 + e i + e (i + (2 * m - k)))) =
                     2 * ((k + 1 : Int) + sumRange (k + 1) (fun i => e i + e (2 * m - i))) := by
        have h1 : ∀ n (g : Nat -> Int), sumRange n (fun i => 2 * g i) = 2 * sumRange n g := by
          intro n g; induction n with
          | zero => simp [sumRange]
          | succ r ihr => simp only [sumRange, ihr]; omega
        have hconst : ∀ n, sumRange n (fun _ => (1 : Int)) = (n : Int) := by
          intro n; induction n with
          | zero => rfl
          | succ r ihr => simp only [sumRange, ihr]; omega
        rw [h1]
        congr 1
        have hsp1 : sumRange (k + 1) (fun i => 1 + e i + e (i + (2 * m - k))) =
                    sumRange (k + 1) (fun _ => (1 : Int)) + sumRange (k + 1) e +
                    sumRange (k + 1) (fun i => e (i + (2 * m - k))) := by
          rw [← sumRange_add, ← sumRange_add]
        rw [hsp1, hconst, hrev_sum, sumRange_add]
        omega
      rw [hsum_eq] at hmod
      simp only [sumRange] at hmod
      have hih_sum : ∀ r, r ≤ k -> (sumRange r (fun i => e i + e (2 * m - i)) - (r : Int)) % 2 = 0 := by
        intro r hr
        induction r with
        | zero => simp [sumRange]
        | succ r ihr =>
          simp only [sumRange]
          have h1 := ihr (by omega)
          have h2 := ih r (by omega) (by omega)
          omega
      have hk_sum := hih_sum k (Nat.le_refl k)
      omega
    have hstrong : ∀ n k, k ≤ n -> k < m -> (e k + e (2 * m - k)) % 2 = 1 := by
      intro n
      induction n with
      | zero =>
        intro k hk hkm
        exact hstep k (fun r hr => by omega) hkm
      | succ n ihn =>
        intro k hk hkm
        exact hstep k (fun r hr hrm => ihn r (by omega) hrm) hkm
    intro k hkm
    exact hstrong k k (Nat.le_refl k) hkm
  intro k hkm
  have hodd := he_odd k hkm
  dsimp only [e] at hodd
  rcases isBinary_getD hbA (i := k) (by omega) with ha1 | ha1 <;>
  rcases isBinary_getD hbB (i := k) (by omega) with hb1 | hb1 <;>
  rcases isBinary_getD hbA (i := 2 * m - k) (by omega) with ha2 | ha2 <;>
  rcases isBinary_getD hbB (i := 2 * m - k) (by omega) with hb2 | hb2 <;>
  (rw [ha1, hb1, ha2, hb2] at hodd ⊢; simp at hodd ⊢)

end Zcp
