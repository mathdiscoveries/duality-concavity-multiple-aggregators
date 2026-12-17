/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DualityConcavityMultipleAggregators
public import Mathlib.Tactic.NormNum

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses (`DualityConcavityMultipleAggregators.Sanity`)

Affirmative and negative unit tests covering every public definition in `Challenge.lean`,
explicit hypothesis-satisfiability witnesses for all 4 binder-bearing compared declarations,
and concrete theorem-application checks for all 11 compared declarations.
-/

@[expose] public section

namespace DualityConcavityMultipleAggregators.Sanity

open DualityConcavityMultipleAggregators
open scoped ENNReal Topology

/-! ### 1. Positive / Nonnegative Vectors and Basic Maps -/

theorem isPosVec_ones_aff : IsPosVec (onesVec 3) := isPosVec_onesVec 3

theorem isPosVec_zero_neg : ¬ IsPosVec (![1, 0] : Fin 2 → ℝ) := by
  intro h; have := h 1; norm_num at this

theorem isNonnegVec_zero_aff : IsNonnegVec (![1, 0] : Fin 2 → ℝ) := by
  intro i; fin_cases i <;> norm_num

theorem isNonnegVec_neg_entry_neg : ¬ IsNonnegVec (![1, -1] : Fin 2 → ℝ) := by
  intro h; have := h 1; norm_num at this

theorem invVec_two_aff : invVec (![2, 4] : Fin 2 → ℝ) 0 = 1 / 2 := by
  simp [invVec]

theorem invVec_two_neg : invVec (![2, 4] : Fin 2 → ℝ) 0 ≠ 2 := by
  simp [invVec]; norm_num

theorem onesVec_eval_aff : onesVec 3 1 = 1 := rfl

theorem onesVec_eval_neg : onesVec 3 1 ≠ 0 := by
  simp [onesVec]

/-! ### 2. Aggregator Axioms: PosMap, Symmetry, Homogeneity, Monotonicity, Normalization, Concavity -/

theorem isPosMap_cvar_aff : IsPosMap (cvar (n := 2) 1) :=
  (cvar_isConcaveYieldAggregator (n := 2) (m := 1) le_rfl (by omega)).1.1

theorem isPosMap_zero_neg : ¬ IsPosMap (fun _ : Fin 2 → ℝ => (0 : ℝ)) := by
  intro h; have := h (onesVec 2) (isPosVec_onesVec 2); norm_num at this

theorem isSymmetric_cvar_aff : IsSymmetric (cvar (n := 2) 1) :=
  (cvar_isConcaveYieldAggregator (n := 2) (m := 1) le_rfl (by omega)).1.2.1

theorem isSymmetric_proj0_neg : ¬ IsSymmetric (fun y : Fin 2 → ℝ => y 0) := by
  intro h
  have h1 := h (Equiv.swap (0 : Fin 2) 1) ![1, 2] (by intro i; fin_cases i <;> norm_num)
  norm_num at h1

theorem isPosHomog_cvar_aff : IsPosHomog (cvar (n := 2) 1) :=
  (cvar_isConcaveYieldAggregator (n := 2) (m := 1) le_rfl (by omega)).1.2.2.1

theorem isPosHomog_const_neg : ¬ IsPosHomog (fun _ : Fin 2 → ℝ => (1 : ℝ)) := by
  intro h
  have h1 := h 2 (onesVec 2) (by norm_num) (isPosVec_onesVec 2)
  norm_num at h1

theorem isMonotoneOnPos_cvar_aff : IsMonotoneOnPos (cvar (n := 2) 1) :=
  (cvar_isConcaveYieldAggregator (n := 2) (m := 1) le_rfl (by omega)).1.2.2.2.1

theorem isMonotoneOnPos_neg_id_neg : ¬ IsMonotoneOnPos (fun y : Fin 2 → ℝ => -(y 0)) := by
  intro h
  have h1 := h ![1, 1] ![2, 1] (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
  norm_num at h1

theorem isStrictMonoCoordOnPos_elemSym1_aff :
    IsStrictMonoCoordOnPos (elemSymQuot (n := 2) 1) :=
  (parallelSum_recurrence_and_marcusLopes_superadditivity.2.2.2 2 1 (by omega) le_rfl (by omega)).2.2

theorem isStrictMonoCoordOnPos_const_neg :
    ¬ IsStrictMonoCoordOnPos (fun _ : Fin 2 → ℝ => (1 : ℝ)) := by
  intro h
  have h1 := h ![1, 1] ![2, 1] (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
    ⟨0, by norm_num⟩
  norm_num at h1

theorem isNormalized_cvar_aff : IsNormalized (cvar (n := 2) 1) :=
  (cvar_isConcaveYieldAggregator (n := 2) (m := 1) le_rfl (by omega)).1.2.2.2.2

theorem isNormalized_two_neg : ¬ IsNormalized (fun _ : Fin 2 → ℝ => (2 : ℝ)) := by
  intro h; unfold IsNormalized at h; norm_num at h

theorem isConcaveOnPos_cvar_aff : IsConcaveOnPos (cvar (n := 2) 1) :=
  (cvar_isConcaveYieldAggregator (n := 2) (m := 1) le_rfl (by omega)).2

theorem isConcaveOnPos_median3_neg :
    ¬ IsConcaveOnPos (lEstimator (Pi.single (⟨1, by omega⟩ : Fin 3) (1 : ℝ))) :=
  (lEstimator_odd_support_and_median_uniqueness (r := 1) le_rfl
    (w := Pi.single (⟨1, by omega⟩ : Fin 3) (1 : ℝ))
    ⟨fun j => by by_cases hj : j = 1 <;> simp [hj], by simp⟩).2.2.2.2.2.2

theorem isSuperadditiveOnPos_elemSym1_aff :
    IsSuperadditiveOnPos (elemSymQuot (n := 2) 1) :=
  (parallelSum_recurrence_and_marcusLopes_superadditivity.2.2.2 2 1 (by omega) le_rfl (by omega)).1

theorem isSuperadditiveOnPos_const_neg :
    ¬ IsSuperadditiveOnPos (fun _ : Fin 2 → ℝ => (1 : ℝ)) := by
  intro h
  have h1 := h (onesVec 2) (onesVec 2) (isPosVec_onesVec 2) (isPosVec_onesVec 2)
  norm_num at h1

theorem isYieldAggregator_cvar_aff : IsYieldAggregator (cvar (n := 2) 1) :=
  (cvar_isConcaveYieldAggregator (n := 2) (m := 1) le_rfl (by omega)).1

theorem isYieldAggregator_zero_neg : ¬ IsYieldAggregator (fun _ : Fin 2 → ℝ => (0 : ℝ)) :=
  fun h => isPosMap_zero_neg h.1

theorem isConcaveYieldAggregator_geomCVaR_aff : IsConcaveYieldAggregator (geomCVaR 1) :=
  (geomCVaR_even_wall_breaker (r := 1) le_rfl).1

theorem isConcaveYieldAggregator_median3_neg :
    ¬ IsConcaveYieldAggregator (lEstimator (Pi.single (⟨1, by omega⟩ : Fin 3) (1 : ℝ))) :=
  fun h => isConcaveOnPos_median3_neg h.2

/-! ### 3. Reciprocal Multiple Aggregator, Duality Factors, Drop Vector, Survival Factor -/

theorem recipMultipleAgg_ones_aff :
    recipMultipleAgg (cvar (n := 2) 1) (onesVec 2) = 1 := by
  unfold recipMultipleAgg
  rw [invVec_onesVec, (cvar_isConcaveYieldAggregator (n := 2) (m := 1) le_rfl (by omega)).1.2.2.2.2]
  norm_num

theorem recipMultipleAgg_ones_neg :
    recipMultipleAgg (cvar (n := 2) 1) (onesVec 2) ≠ 0 := by
  rw [recipMultipleAgg_ones_aff]; norm_num

theorem dualityUpper_geomCVaR_aff : dualityUpper (geomCVaR 1) = 1 :=
  (geomCVaR_even_wall_breaker (r := 1) le_rfl).2.1

theorem dualityUpper_geomCVaR_neg : dualityUpper (geomCVaR 1) ≠ ⊤ := by
  rw [dualityUpper_geomCVaR_aff]; exact ENNReal.one_ne_top

theorem dualityLower_geomCVaR_aff : dualityLower (geomCVaR 1) = ENNReal.ofReal 2 := by
  rw [(geomCVaR_even_wall_breaker (r := 1) le_rfl).2.2.1]
  norm_num

theorem dualityLower_geomCVaR_neg : dualityLower (geomCVaR 1) ≠ 1 := by
  rw [dualityLower_geomCVaR_aff]
  intro h
  have := congrArg ENNReal.toReal h
  norm_num at this

theorem dualDistortion_central3_aff : dualDistortion (centralElemSymQuot (n := 3)) = 1 :=
  (centralElemSymQuotient_properties_and_gap.1 3 (by omega)).2.2.2

theorem dualDistortion_geomCVaR1_neg : dualDistortion (geomCVaR 1) ≠ 1 := by
  rw [(geomCVaR_even_wall_breaker (r := 1) le_rfl).2.2.2.1]
  intro h
  have := congrArg ENNReal.toReal h
  norm_num at this

theorem dropVec_eval_aff : dropVec 3 1 (1 / 4 : ℝ) 0 = 1 ∧ dropVec 3 1 (1 / 4 : ℝ) 2 = 1 / 4 := by
  simp [dropVec]

theorem dropVec_eval_neg : dropVec 3 1 (1 / 4 : ℝ) 2 ≠ 1 := by
  simp [dropVec]

theorem survivalFactor_Q3_aff :
    survivalFactor (centralElemSymQuot (n := 3)) 1 = 1 / 2 := by
  have h := (centralElemSymQuotient_properties_and_gap.2.1 1 le_rfl).1 1 le_rfl (by omega)
  rw [h]; norm_num

theorem survivalFactor_Q3_neg :
    survivalFactor (centralElemSymQuot (n := 3)) 1 ≠ 0 := by
  rw [survivalFactor_Q3_aff]; norm_num

/-! ### 4. Order Statistics, Simplex, Support, L-Estimators, CVaR, Geometric-CVaR -/

theorem orderStat_swap_aff :
    orderStat (![3, 1, 2] : Fin 3 → ℝ) 0 = 1 := by
  have hPerm : (![3, 1, 2] : Fin 3 → ℝ) ∘ ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) =
      ![1, 2, 3] := by
    ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have hMono : Monotone (![1, 2, 3] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Fin.le_iff_val_le_val] at hij ⊢
    all_goals norm_num
  have hOS : orderStat (![3, 1, 2] : Fin 3 → ℝ) = ![1, 2, 3] := by
    rw [← orderStat_comp_perm (![3, 1, 2] : Fin 3 → ℝ)
      ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)), hPerm, orderStat_eq_of_monotone hMono]
  rw [hOS]; rfl

theorem orderStat_swap_neg :
    orderStat (![3, 1, 2] : Fin 3 → ℝ) 0 ≠ 3 := by
  rw [orderStat_swap_aff]; norm_num

theorem isProbSimplex_cvar_aff : IsProbSimplex (cvarWeights 3 2) :=
  cvarWeights_isProbSimplex (by omega) (by omega)

theorem isProbSimplex_zero_neg : ¬ IsProbSimplex (fun _ : Fin 2 => (0 : ℝ)) := by
  rintro ⟨_, h⟩; norm_num at h

theorem maxSupportOne_cvar_aff : maxSupportOne (cvarWeights 3 2) = 2 := by
  rw [maxSupportOne_eq_iff isProbSimplex_cvar_aff (by omega) (by omega)]
  refine ⟨by simp [cvarWeights], fun j hj => by
    have : ¬ ((j : ℕ) < 2) := by omega
    simp [cvarWeights, this]⟩

theorem maxSupportOne_cvar_neg : maxSupportOne (cvarWeights 3 2) ≠ 3 := by
  rw [maxSupportOne_cvar_aff]; omega

theorem lEstimator_ones_aff : lEstimator (cvarWeights 3 2) (onesVec 3) = 1 :=
  (lEstimator_isYieldAggregator isProbSimplex_cvar_aff).2.2.2.2

theorem lEstimator_ones_neg : lEstimator (cvarWeights 3 2) (onesVec 3) ≠ 0 := by
  rw [lEstimator_ones_aff]; norm_num

theorem cvarWeights_eval_aff : cvarWeights 3 2 0 = 1 / 2 ∧ cvarWeights 3 2 2 = 0 := by
  simp [cvarWeights]

theorem cvarWeights_eval_neg : cvarWeights 3 2 0 ≠ 0 := by
  simp [cvarWeights]

theorem cvar_ones_aff : cvar 3 2 (onesVec 3) = 1 :=
  (cvar_isConcaveYieldAggregator (n := 3) (m := 2) (by omega) (by omega)).1.2.2.2.2

theorem cvar_ones_neg : cvar 3 2 (onesVec 3) ≠ 0 := by
  rw [cvar_ones_aff]; norm_num

theorem geomCVaR_ones_aff : geomCVaR 2 (onesVec 4) = 1 :=
  (geomCVaR_even_wall_breaker (r := 2) (by omega)).1.1.2.2.2.2

theorem geomCVaR_ones_neg : geomCVaR 2 (onesVec 4) ≠ 0 := by
  rw [geomCVaR_ones_aff]; norm_num

/-! ### 5. Elementary Symmetric Polynomials, Parallel Sum, `Q_n^*`, `B_n`, `balancedDomain` -/

theorem elemSym_eval_aff : elemSym 2 (![2, 3] : Fin 2 → ℝ) = 6 := by
  rw [elemSym_split_coord 1 (![2, 3] : Fin 2 → ℝ) 0, elemSym_of_gt (by omega : 1 < 2),
    zero_add, elemSym_one]
  simp [deleteCoord]
  norm_num

theorem elemSym_eval_neg : elemSym 2 (![2, 3] : Fin 2 → ℝ) ≠ 5 := by
  rw [elemSym_eval_aff]; norm_num

theorem elemSymQuot_eval_aff : elemSymQuot 2 2 (![2, 3] : Fin 2 → ℝ) = 6 / 5 := by
  unfold elemSymQuot
  rw [elemSym_eval_aff, show (2 - 1 : ℕ) = 1 from rfl, elemSym_one, Fin.sum_univ_two]
  norm_num

theorem elemSymQuot_eval_neg : elemSymQuot 2 2 (![2, 3] : Fin 2 → ℝ) ≠ 1 := by
  rw [elemSymQuot_eval_aff]; norm_num

theorem parallelSum_eval_aff : parallelSum 2 2 = 1 := by
  unfold parallelSum; norm_num

theorem parallelSum_eval_neg : parallelSum 2 2 ≠ 2 := by
  rw [parallelSum_eval_aff]; norm_num

theorem deleteCoord_eval_aff : deleteCoord (![10, 20, 30] : Fin 3 → ℝ) 1 = ![10, 30] := by
  ext i; fin_cases i <;> rfl

theorem deleteCoord_eval_neg : deleteCoord (![10, 20, 30] : Fin 3 → ℝ) 1 1 ≠ 20 := by
  rw [deleteCoord_eval_aff]; norm_num

theorem centralElemSymQuot_eval_aff : centralElemSymQuot 2 (![4, 9] : Fin 2 → ℝ) = 6 := by
  have h2 : elemSym 2 (![4, 9] : Fin 2 → ℝ) = 36 := by
    rw [elemSym_split_coord 1 (![4, 9] : Fin 2 → ℝ) 0, elemSym_of_gt (by omega : 1 < 2),
      zero_add, elemSym_one]
    simp [deleteCoord]
    norm_num
  have h0 : 0 < elemSym 0 (![4, 9] : Fin 2 → ℝ) := by rw [elemSym_zero]; exact zero_lt_one
  rw [centralElemSymQuot_even_eq (r := 1) le_rfl h0 (by rw [h2]; norm_num)]
  rw [h2, show (1 - 1 : ℕ) = 0 from rfl, elemSym_zero, div_one]
  rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem centralElemSymQuot_eval_neg : centralElemSymQuot 2 (![4, 9] : Fin 2 → ℝ) ≠ 5 := by
  rw [centralElemSymQuot_eval_aff]; norm_num

theorem balancedScore_eval_aff : balancedScore (1 / 2) = -1 / 2 ∧ balancedScore 2 = 1 / 2 := by
  unfold balancedScore; norm_num

theorem balancedScore_eval_neg : balancedScore 2 ≠ 1 := by
  rw [balancedScore_eval_aff.2]; norm_num

theorem balancedScoreSum_ones_aff : balancedScoreSum (onesVec 3) 1 = 0 := by
  simp [balancedScoreSum, onesVec, balancedScore_one]

theorem balancedScoreSum_ones_neg : balancedScoreSum (onesVec 3) 2 ≠ 0 := by
  unfold balancedScoreSum onesVec balancedScore
  norm_num

theorem balancedDeviationMean_ones_aff : balancedDeviationMean 3 (onesVec 3) = 1 :=
  (concave_duality_breakdown_tradeoff_and_balanced_mean.2 3 (by omega)).2.1.1.2.2.2.2

theorem balancedDeviationMean_ones_neg : balancedDeviationMean 3 (onesVec 3) ≠ 2 := by
  rw [balancedDeviationMean_ones_aff]; norm_num

theorem posIdx_eval_aff : (posIdx (![1, 0, 2] : Fin 3 → ℝ)).card = 2 := by
  have h : posIdx (![1, 0, 2] : Fin 3 → ℝ) = {0, 2} := by
    ext i; fin_cases i <;> simp [posIdx]
  rw [h]; decide

theorem posIdx_eval_neg : (posIdx (![1, 0, 2] : Fin 3 → ℝ)).card ≠ 3 := by
  rw [posIdx_eval_aff]; omega

theorem balancedDomain_mem_aff : (![1, 0, 2] : Fin 3 → ℝ) ∈ balancedDomain 3 := by
  refine ⟨fun i => by fin_cases i <;> norm_num, ?_⟩
  rw [posIdx_eval_aff]; omega

theorem balancedDomain_notMem_neg : (![1, 0, 0] : Fin 3 → ℝ) ∉ balancedDomain 3 := by
  rintro ⟨_, h⟩
  have hEq : posIdx (![1, 0, 0] : Fin 3 → ℝ) = {0} := by
    ext i; fin_cases i <;> simp [posIdx]
  rw [hEq] at h; simp at h

/-! ### 6. Positive-Filtered Multiples, `Ω_n`, and Companion Variadic Definitions -/

theorem filteredHM_eval_aff : filteredHM (![1, 0, 3] : Fin 3 → ℝ) = 1 / 2 := by
  unfold filteredHM
  have hEq : posIdx (![1, 0, 3] : Fin 3 → ℝ) = {0, 2} := by
    ext i; fin_cases i <;> simp [posIdx]
  rw [hEq]; norm_num

theorem filteredHM_eval_neg : filteredHM (![1, 0, 3] : Fin 3 → ℝ) ≠ 1 := by
  rw [filteredHM_eval_aff]; norm_num

theorem filteredAgg_eval_aff :
    filteredAgg (![10, 20, 30] : Fin 3 → ℝ) (![1, -5, 3] : Fin 3 → ℝ) = 10 := by
  unfold filteredAgg
  have hEq : posIdx (![1, -5, 3] : Fin 3 → ℝ) = {0, 2} := by
    ext i; fin_cases i <;> simp [posIdx]
  rw [hEq]; norm_num

theorem filteredAgg_eval_neg :
    filteredAgg (![10, 20, 30] : Fin 3 → ℝ) (![1, -5, 3] : Fin 3 → ℝ) ≠ 15 := by
  rw [filteredAgg_eval_aff]; norm_num

theorem filteredAM_eval_aff :
    filteredAM (![10, 20, 30] : Fin 3 → ℝ) (![1, -5, 3] : Fin 3 → ℝ) = 10 := by
  unfold filteredAM
  have hEq : posIdx (![1, -5, 3] : Fin 3 → ℝ) = {0, 2} := by
    ext i; fin_cases i <;> simp [posIdx]
  rw [hEq]; norm_num

theorem filteredAM_eval_neg :
    filteredAM (![10, 20, 30] : Fin 3 → ℝ) (![1, -5, 3] : Fin 3 → ℝ) ≠ 0 := by
  rw [filteredAM_eval_aff]; norm_num

theorem centralQuotientDomain_mem_aff : (![1, 1, 0] : Fin 3 → ℝ) ∈ centralQuotientDomain 3 := by
  have h := (zeroEarnings_cliffs_and_centralQuotient_smooth_extension.2.1 3 (by omega)).2.2.1
    (![1, 1, 0] : Fin 3 → ℝ) (fun i => by fin_cases i <;> norm_num)
  rw [h]
  have hEq : posIdx (![1, 1, 0] : Fin 3 → ℝ) = {0, 1} := by
    ext i; fin_cases i <;> simp [posIdx]
  rw [hEq]; simp

theorem centralQuotientDomain_notMem_neg : (![1, 0, 0] : Fin 3 → ℝ) ∉ centralQuotientDomain 3 := by
  have h := (zeroEarnings_cliffs_and_centralQuotient_smooth_extension.2.1 3 (by omega)).2.2.1
    (![1, 0, 0] : Fin 3 → ℝ) (fun i => by fin_cases i <;> norm_num)
  rw [h]
  have hEq : posIdx (![1, 0, 0] : Fin 3 → ℝ) = {0} := by
    ext i; fin_cases i <;> simp [posIdx]
  rw [hEq]; simp

theorem isPosPairVec_aff : IsPosPairVec (![(10, 2), (20, 5)] : Fin 2 → ℝ × ℝ) := by
  intro i; fin_cases i <;> norm_num

theorem isPosPairVec_neg : ¬ IsPosPairVec (![(10, 0), (20, 5)] : Fin 2 → ℝ × ℝ) := by
  intro h; have := (h 0).2; norm_num at this

theorem mergeLastTwoPairs_aff :
    mergeLastTwoPairs (![(10, 2), (20, 5)] : Fin 2 → ℝ × ℝ) 0 = (30, 7) := by
  simp [mergeLastTwoPairs]; norm_num

theorem mergeLastTwoPairs_neg :
    mergeLastTwoPairs (![(10, 2), (20, 5)] : Fin 2 → ℝ × ℝ) 0 ≠ (10, 2) := by
  rw [mergeLastTwoPairs_aff]; norm_num

theorem isAdmissibleTriple_aff : IsAdmissibleTriple (100, 0, 10) := by
  unfold IsAdmissibleTriple; norm_num

theorem isAdmissibleTriple_neg : ¬ IsAdmissibleTriple (100, -1, 10) := by
  rintro ⟨_, h, _⟩; norm_num at h

theorem mergeLastTwoTriples_aff :
    mergeLastTwoTriples (![(100, 40, 12), (200, 80, 28)] : Fin 2 → ℝ × ℝ × ℝ) 0 = (300, 120, 40) := by
  simp [mergeLastTwoTriples]; norm_num

theorem mergeLastTwoTriples_neg :
    mergeLastTwoTriples (![(100, 40, 12), (200, 80, 28)] : Fin 2 → ℝ × ℝ × ℝ) 0 ≠ (100, 40, 12) := by
  rw [mergeLastTwoTriples_aff]; norm_num

theorem mmTaxMultiple_eval_aff :
    mmTaxMultiple (1 / 4) (![(100, 40, 12), (200, 80, 28)] : Fin 2 → ℝ × ℝ × ℝ) = 39 / 4 := by
  unfold mmTaxMultiple; rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num

theorem mmTaxMultiple_eval_neg :
    mmTaxMultiple (1 / 4) (![(100, 40, 12), (200, 80, 28)] : Fin 2 → ℝ × ℝ × ℝ) ≠ 10 := by
  rw [mmTaxMultiple_eval_aff]; norm_num

/-! ### 7. Concrete Theorem-Application Checks and Hypothesis-Satisfiability Witnesses -/

/-- Concrete theorem-application check for Theorem 7 (`lEstimator_even_duality_infinite`). -/
theorem witness_theorem1_even_impossibility :
    dualDistortion (lEstimator (cvarWeights 2 1)) = ⊤ :=
  (lEstimator_even_duality_infinite (r := 1) le_rfl
    (cvarWeights_isProbSimplex (n := 2) (m := 1) le_rfl (by omega))).1

/-- Concrete theorem-application check for Theorem 8 (`lEstimator_odd_support_and_median_uniqueness`). -/
theorem witness_theorem2_odd_median :
    dualDistortion (lEstimator (Pi.single (⟨1, by omega⟩ : Fin 3) (1 : ℝ))) = 1 :=
  ((lEstimator_odd_support_and_median_uniqueness (r := 1) le_rfl
    (w := Pi.single (⟨1, by omega⟩ : Fin 3) (1 : ℝ))
    ⟨fun j => by by_cases hj : j = 1 <;> simp [hj], by simp⟩).2.2.2.2.2.1).mpr rfl

/-- Concrete theorem-application check for Theorem 9 (`coherent_owa_concavity_and_minimax_duality`). -/
theorem witness_theorem3_minimax_cvar :
    dualDistortion (cvar 3 2) = ENNReal.ofReal 4 := by
  rw [(coherent_owa_concavity_and_minimax_duality.2 1 le_rfl).2.1]
  norm_num

/-- Concrete theorem-application check for Theorem 10 (`geomCVaR_even_wall_breaker`). -/
theorem witness_theorem4_geomCVaR_four :
    dualDistortion (geomCVaR 2) = ENNReal.ofReal 6 := by
  rw [(geomCVaR_even_wall_breaker (r := 2) (by omega)).2.2.2.1]
  norm_num

/-- Concrete theorem-application check for Theorem 11 (`concave_duality_breakdown_tradeoff_and_balanced_mean`). -/
theorem witness_theorem5_balanced_four :
    survivalFactor (balancedDeviationMean 4) 1 = 2 / 3 := by
  have h := (concave_duality_breakdown_tradeoff_and_balanced_mean.2 4 (by omega)).2.2.2.2.1
    1 le_rfl (by omega)
  rw [h]; norm_num

/-- Concrete theorem-application check for Theorem 12 (`half_sample_breakdown_impossibility`). -/
theorem witness_theorem6_half_sample_sharp :
    balancedDeviationMean 4 (dropVec 4 2 (1 / 4 : ℝ)) = 1 / 2 ∧
    centralElemSymQuot 4 (dropVec 4 2 (1 / 4 : ℝ)) = 1 / 2 := by
  have h := half_sample_breakdown_impossibility.2 2 (by omega) (1 / 4 : ℝ) (by norm_num) (by norm_num)
  have hSqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨by rw [h.1, hSqrt], by rw [h.2, hSqrt]⟩

/-- Concrete theorem-application check for Classical Background Lemma 13
(`parallelSum_recurrence_and_marcusLopes_superadditivity`). -/
theorem witness_lemma1_parallel_recurrence :
    elemSymQuot 3 2 (![1, 2, 3] : Fin 3 → ℝ) =
      (2 : ℝ)⁻¹ * ∑ i : Fin 3,
        parallelSum ((![1, 2, 3] : Fin 3 → ℝ) i) (elemSymQuot 2 1 (deleteCoord ![1, 2, 3] i)) :=
  parallelSum_recurrence_and_marcusLopes_superadditivity.1 2 2 (by omega) le_rfl (by omega)
    ![1, 2, 3] (by intro i; fin_cases i <;> norm_num)

/-- Concrete theorem-application check for Theorem 14 (`centralElemSymQuotient_properties_and_gap`). -/
theorem witness_theorem7_gap_five :
    survivalFactor (balancedDeviationMean 5) 1 -
      survivalFactor (centralElemSymQuot 5) 1 = 1 / 12 := by
  have h := ((centralElemSymQuotient_properties_and_gap.2.2.1 2 (by omega)).2.2 1 le_rfl (by omega)).1
  rw [h]; norm_num

/-- Concrete theorem-application check for Theorem 15 (`zeroEarnings_cliffs_and_centralQuotient_smooth_extension`). -/
theorem witness_theorem8_zero_slope :
    ∃ dQ dM : ℝ, 0 < dQ ∧ dM < 0 ∧
      HasDerivAt (fun t : ℝ => centralElemSymQuot 3 (Function.update (![1, 1, 0] : Fin 3 → ℝ) 2 t)) dQ 0 ∧
      HasDerivAt (fun t : ℝ => (centralElemSymQuot 3 (Function.update (![1, 1, 0] : Fin 3 → ℝ) 2 t))⁻¹) dM 0 :=
  (zeroEarnings_cliffs_and_centralQuotient_smooth_extension.2.1 3 (by omega)).2.2.2.2.2.2
    ![1, 1, 0] centralQuotientDomain_mem_aff (fun i => by fin_cases i <;> norm_num) 2 rfl

/-- Concrete theorem-application check for Companion Proposition 16 (`variadic_pair_merge_envelope_and_breakdown`). -/
theorem witness_prop9_apply_theorem :
    ∀ xs : Fin 2 → ℝ × ℝ, IsPosPairVec xs →
      (1 : ℝ) ^ (2 - 1) * ((∑ i, (xs i).1) / (∑ i, (xs i).2)) =
        (∑ i, (xs i).1) / (∑ i, (xs i).2) := by
  have hSharp := variadic_pair_merge_envelope_and_breakdown.2 1 le_rfl
  have hApply := variadic_pair_merge_envelope_and_breakdown.1 1 le_rfl
    (fun n xs => (1 : ℝ) ^ (n - 1) * ((∑ i, (xs i).1) / (∑ i, (xs i).2)))
    hSharp.1 hSharp.2.1
  intro xs hxs
  exact hApply.2.1 rfl 2 (by omega) xs hxs

/-- Concrete theorem-application check for Companion Proposition 17 (`mm_tau_enterprise_multiple_uniqueness_and_gap`). -/
theorem witness_prop10_mm_tau_gap :
    mmTaxMultiple 0 (![(100, 40, 12), (200, 80, 28)] : Fin 2 → ℝ × ℝ × ℝ) -
      mmTaxMultiple (1 / 4) (![(100, 40, 12), (200, 80, 28)] : Fin 2 → ℝ × ℝ × ℝ) = 3 / 4 := by
  have h := ((mm_tau_enterprise_multiple_uniqueness_and_gap (τ := 1 / 4) (by norm_num) (by norm_num)).2.2.2.2
    2 (by omega) ![(100, 40, 12), (200, 80, 28)] (fun i => by fin_cases i <;> unfold IsAdmissibleTriple <;> norm_num)).1
  rw [h, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

/-- Hypothesis-satisfiability witness for Theorem 7 (`lEstimator_even_duality_infinite`). -/
theorem lEstimator_even_duality_infinite_nonvacuous :
    ∃ (r : ℕ) (_ : 1 ≤ r) (w : Fin (2 * r) → ℝ) (_ : IsProbSimplex w), True :=
  ⟨1, le_rfl, cvarWeights 2 1, cvarWeights_isProbSimplex (by omega) (by omega), trivial⟩

/-- Hypothesis-satisfiability witness for Theorem 8 (`lEstimator_odd_support_and_median_uniqueness`). -/
theorem lEstimator_odd_support_and_median_uniqueness_nonvacuous :
    ∃ (r : ℕ) (_ : 1 ≤ r) (w : Fin (2 * r + 1) → ℝ) (_ : IsProbSimplex w), True :=
  ⟨1, le_rfl, cvarWeights 3 2, cvarWeights_isProbSimplex (by omega) (by omega), trivial⟩

/-- Hypothesis-satisfiability witness for Theorem 10 (`geomCVaR_even_wall_breaker`). -/
theorem geomCVaR_even_wall_breaker_nonvacuous :
    ∃ (r : ℕ) (_ : 1 ≤ r), True :=
  ⟨1, le_rfl, trivial⟩

/-- Hypothesis-satisfiability witness for Companion Proposition 17
(`mm_tau_enterprise_multiple_uniqueness_and_gap`). -/
theorem mm_tau_enterprise_multiple_uniqueness_and_gap_nonvacuous :
    ∃ (τ : ℝ) (_ : 0 ≤ τ) (_ : τ < 1), True :=
  ⟨1 / 4, by norm_num, by norm_num, trivial⟩

end DualityConcavityMultipleAggregators.Sanity
