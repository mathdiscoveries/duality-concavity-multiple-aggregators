/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DualityConcavityMultipleAggregators.OrderStats
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# L-Estimator Parity Dichotomy and Coherent OWA Minimax (`DualityConcavityMultipleAggregators.LEstimators`)

Pure-kernel proofs of:
- Theorem 7 (`lEstimator_even_duality_infinite`): even-`n` L-estimator impossibility.
- Theorem 8 (`lEstimator_odd_support_and_median_uniqueness`): odd-`n` support characterization,
  exact duality distortion `w_{r + 1}⁻²`, sample median uniqueness, and non-concavity.
- Theorem 9 (`coherent_owa_concavity_and_minimax_duality`): spectral-risk coherence if and only if
  antitone weights and odd-`n` minimax constant `(r + 1)²` uniquely attained by `C_{r + 1}`.
-/

@[expose] public section

namespace DualityConcavityMultipleAggregators

open scoped ENNReal

/-! ### 1. Support Characterization Helpers for `maxSupportOne` -/

lemma simplex_exists_pos {n : ℕ} {w : Fin n → ℝ} (hw : IsProbSimplex w) :
    ∃ j : Fin n, 0 < w j := by
  by_contra h
  push Not at h
  have h0 : ∑ j : Fin n, w j = 0 :=
    Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hw.1 j)
  linarith [hw.2]

lemma maxSupportOne_bounds {n : ℕ} {w : Fin n → ℝ} (hw : IsProbSimplex w) :
    1 ≤ maxSupportOne w ∧ maxSupportOne w ≤ n := by
  obtain ⟨j₀, hj₀⟩ := simplex_exists_pos hw
  have hmem : j₀ ∈ Finset.univ.filter (fun j : Fin n => 0 < w j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
  constructor
  · have hle : (j₀ : ℕ) + 1 ≤ maxSupportOne w :=
      Finset.le_sup (f := fun j : Fin n => (j : ℕ) + 1) hmem
    omega
  · unfold maxSupportOne
    exact Finset.sup_le fun j _ => by omega

lemma maxSupportOne_spec {n : ℕ} {w : Fin n → ℝ} (hw : IsProbSimplex w) :
    ∃ (hs1 : 1 ≤ maxSupportOne w) (hsn : maxSupportOne w ≤ n),
      0 < w ⟨maxSupportOne w - 1, by omega⟩ ∧
      ∀ j : Fin n, maxSupportOne w ≤ (j : ℕ) → w j = 0 := by
  have ⟨hs1, hsn⟩ := maxSupportOne_bounds hw
  refine ⟨hs1, hsn, ?_, ?_⟩
  · set S := Finset.univ.filter (fun j : Fin n => 0 < w j)
    obtain ⟨j₀, hj₀⟩ := simplex_exists_pos hw
    have hne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
    obtain ⟨j, hjS, hjMax⟩ := Finset.exists_mem_eq_sup S hne (fun j : Fin n => (j : ℕ) + 1)
    have hpos : 0 < w j := (Finset.mem_filter.mp hjS).2
    have hval : j = ⟨maxSupportOne w - 1, by omega⟩ := by
      ext
      change (j : ℕ) = maxSupportOne w - 1
      have : maxSupportOne w = (j : ℕ) + 1 := hjMax
      omega
    rwa [← hval]
  · intro j hj
    by_contra hne
    have hpos : 0 < w j := lt_of_le_of_ne (hw.1 j) (Ne.symm hne)
    have hmem : j ∈ Finset.univ.filter (fun j : Fin n => 0 < w j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
    have hle : (j : ℕ) + 1 ≤ maxSupportOne w :=
      Finset.le_sup (f := fun j : Fin n => (j : ℕ) + 1) hmem
    omega

lemma maxSupportOne_eq_iff {n : ℕ} {w : Fin n → ℝ} (hw : IsProbSimplex w)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    maxSupportOne w = s ↔
      0 < w ⟨s - 1, by omega⟩ ∧ ∀ j : Fin n, s ≤ (j : ℕ) → w j = 0 := by
  constructor
  · intro hEq
    obtain ⟨hs1', hsn', hpos, hzero⟩ := maxSupportOne_spec hw
    refine ⟨?_, ?_⟩
    · have hIdx : (⟨s - 1, by omega⟩ : Fin n) = ⟨maxSupportOne w - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hIdx]
    · intro j hj
      exact hzero j (by omega)
  · rintro ⟨hpos, hzero⟩
    apply le_antisymm
    · unfold maxSupportOne
      refine Finset.sup_le fun j hj => ?_
      have hjpos : 0 < w j := (Finset.mem_filter.mp hj).2
      by_contra hgt
      push Not at hgt
      have := hzero j (by omega)
      linarith
    · have hmem : (⟨s - 1, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun j : Fin n => 0 < w j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      have hle : ((⟨s - 1, by omega⟩ : Fin n) : ℕ) + 1 ≤ maxSupportOne w :=
        Finset.le_sup (f := fun j : Fin n => (j : ℕ) + 1) hmem
      dsimp at hle
      omega

/-! ### 2. Two-Sided Product Bracket for L-Estimators -/

lemma lEstimator_bounds_at_idx {n : ℕ} {w : Fin n → ℝ} (hw : IsProbSimplex w)
    {sIdx : Fin n} (hsIdx : (sIdx : ℕ) + 1 = maxSupportOne w)
    {y : Fin n → ℝ} (hy : IsPosVec y) :
    w sIdx * orderStat y sIdx ≤ lEstimator w y ∧ lEstimator w y ≤ orderStat y sIdx := by
  obtain ⟨_, _, _, hzero⟩ := maxSupportOne_spec hw
  constructor
  · unfold lEstimator
    exact Finset.single_le_sum (fun j _ => mul_nonneg (hw.1 j) (orderStat_pos hy j).le)
      (Finset.mem_univ sIdx)
  · unfold lEstimator
    calc ∑ j : Fin n, w j * orderStat y j
        ≤ ∑ j : Fin n, w j * orderStat y sIdx := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : (j : ℕ) < maxSupportOne w
          · have hle : j ≤ sIdx := by change (j : ℕ) ≤ (sIdx : ℕ); omega
            exact mul_le_mul_of_nonneg_left (orderStat_monotone y hle) (hw.1 j)
          · push Not at hj
            rw [hzero j hj, zero_mul, zero_mul]
      _ = (∑ j : Fin n, w j) * orderStat y sIdx := by rw [Finset.sum_mul]
      _ = orderStat y sIdx := by rw [hw.2, one_mul]

lemma lEstimator_product_bracket {n : ℕ} {w : Fin n → ℝ} (hw : IsProbSimplex w)
    {sIdx : Fin n} (hsIdx : (sIdx : ℕ) + 1 = maxSupportOne w)
    {y : Fin n → ℝ} (hy : IsPosVec y) :
    (w sIdx) ^ 2 * (orderStat y sIdx / orderStat y sIdx.rev) ≤
      lEstimator w y * lEstimator w (invVec y) ∧
    lEstimator w y * lEstimator w (invVec y) ≤
      orderStat y sIdx / orderStat y sIdx.rev := by
  have h1 := lEstimator_bounds_at_idx hw hsIdx hy
  have h2 := lEstimator_bounds_at_idx hw hsIdx (isPosVec_invVec hy)
  have hinv : orderStat (invVec y) sIdx = (orderStat y sIdx.rev)⁻¹ :=
    congr_fun (orderStat_invVec hy) sIdx
  rw [hinv] at h2
  have hpos1 : 0 ≤ w sIdx * orderStat y sIdx :=
    mul_nonneg (hw.1 sIdx) (orderStat_pos hy sIdx).le
  have hpos2 : 0 ≤ w sIdx * (orderStat y sIdx.rev)⁻¹ :=
    mul_nonneg (hw.1 sIdx) (inv_nonneg.mpr (orderStat_pos hy sIdx.rev).le)
  have hposY : 0 ≤ lEstimator w y := le_trans hpos1 h1.1
  constructor
  · have hm := mul_le_mul h1.1 h2.1 hpos2 hposY
    calc (w sIdx) ^ 2 * (orderStat y sIdx / orderStat y sIdx.rev)
        = (w sIdx * orderStat y sIdx) * (w sIdx * (orderStat y sIdx.rev)⁻¹) := by
            rw [div_eq_mul_inv]; ring
      _ ≤ lEstimator w y * lEstimator w (invVec y) := hm
  · have hm := mul_le_mul h1.2 h2.2 (le_trans hpos2 h2.1) (orderStat_pos hy sIdx).le
    simpa [div_eq_mul_inv] using hm

/-! ### 3. Theorem 7: Even-Parity L-Estimator Impossibility -/

/-- Theorem 7 (`lEstimator_even_duality_infinite`, L-Estimator Even-Parity Impossibility). -/
theorem lEstimator_even_duality_infinite {r : ℕ} (hr : 1 ≤ r)
    {w : Fin (2 * r) → ℝ} (hw : IsProbSimplex w) :
    dualDistortion (lEstimator w) = ⊤ ∧
    (r + 1 ≤ maxSupportOne w → dualityUpper (lEstimator w) = ⊤) ∧
    (maxSupportOne w ≤ r →
      dualityLower (lEstimator w) = ⊤ ∧ dualityUpper (lEstimator w) = 1) := by
  obtain ⟨hs1, hsn, hpos, _⟩ := maxSupportOne_spec hw
  set s := maxSupportOne w
  set sIdx : Fin (2 * r) := ⟨s - 1, by omega⟩
  have hsIdx : (sIdx : ℕ) + 1 = maxSupportOne w := by dsimp [sIdx, s]; omega
  have hUpper : r + 1 ≤ s → dualityUpper (lEstimator w) = ⊤ := by
    intro hs
    apply dualityUpper_eq_top_of_unbounded
    intro B
    set M : ℝ := max 2 (B / (w sIdx) ^ 2 + 1)
    have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_left _ _)
    have hMpos : 0 < M := by linarith
    refine ⟨dropVec (2 * r) r M, isPosVec_dropVec (by omega) hMpos, ?_⟩
    have hBr := (lEstimator_product_bracket hw hsIdx (isPosVec_dropVec (n := 2 * r) (k := r) (by omega) hMpos)).1
    have hOS1 : orderStat (dropVec (2 * r) r M) sIdx = M := by
      rw [orderStat_dropVec_of_one_le (by omega) hM1]
      unfold dropVec
      have : ¬ ((sIdx : ℕ) < 2 * r - r) := by dsimp [sIdx]; omega
      simp [this]
    have hOS2 : orderStat (dropVec (2 * r) r M) sIdx.rev = 1 := by
      rw [orderStat_dropVec_of_one_le (by omega) hM1]
      unfold dropVec
      have hrev : (sIdx.rev : ℕ) = 2 * r - 1 - (s - 1) := by
        have := Fin.val_rev sIdx; dsimp [sIdx] at *; omega
      have hcond : (sIdx.rev : ℕ) < 2 * r - r := by omega
      simp only [hcond, ↓reduceIte]
    rw [hOS1, hOS2, div_one] at hBr
    have hw2pos : 0 < (w sIdx) ^ 2 := sq_pos_of_pos hpos
    have hMge : B / (w sIdx) ^ 2 + 1 ≤ M := le_max_right _ _
    have hB : B ≤ (w sIdx) ^ 2 * M := by
      have := mul_le_mul_of_nonneg_left hMge hw2pos.le
      have hmul : (w sIdx) ^ 2 * (B / (w sIdx) ^ 2 + 1) = B + (w sIdx) ^ 2 := by
        field_simp
      linarith
    exact le_trans hB hBr
  have hLower : s ≤ r → dualityLower (lEstimator w) = ⊤ ∧ dualityUpper (lEstimator w) = 1 := by
    intro hs
    constructor
    · apply dualityLower_eq_top_of_inf_zero (lEstimator_isYieldAggregator hw).1
      intro ε hε
      set M : ℝ := max 2 (ε⁻¹ + 1)
      have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_left _ _)
      have hMpos : 0 < M := by linarith
      refine ⟨dropVec (2 * r) r M, isPosVec_dropVec (by omega) hMpos, ?_⟩
      have hBr := (lEstimator_product_bracket hw hsIdx (isPosVec_dropVec (n := 2 * r) (k := r) (by omega) hMpos)).2
      have hOS1 : orderStat (dropVec (2 * r) r M) sIdx = 1 := by
        rw [orderStat_dropVec_of_one_le (by omega) hM1]
        unfold dropVec
        have : (sIdx : ℕ) < 2 * r - r := by dsimp [sIdx]; omega
        simp [this]
      have hOS2 : orderStat (dropVec (2 * r) r M) sIdx.rev = M := by
        rw [orderStat_dropVec_of_one_le (by omega) hM1]
        unfold dropVec
        have hrev : (sIdx.rev : ℕ) = 2 * r - 1 - (s - 1) := by
          have := Fin.val_rev sIdx; dsimp [sIdx] at *; omega
        have hcond : ¬ ((sIdx.rev : ℕ) < 2 * r - r) := by omega
        simp only [hcond, ↓reduceIte]
      rw [hOS1, hOS2] at hBr
      have hMinv : 1 / M ≤ ε := by
        have h1 : ε⁻¹ < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        rw [one_div]
        have := inv_anti₀ (inv_pos.mpr hε) h1.le
        simpa using this
      exact le_trans hBr hMinv
    · apply dualityUpper_eq_one_of_le_one (lEstimator_isYieldAggregator hw).2.2.2.2
      intro y hy
      have hBr := (lEstimator_product_bracket hw hsIdx hy).2
      have hleIdx : sIdx ≤ sIdx.rev := by
        change (sIdx : ℕ) ≤ (sIdx.rev : ℕ)
        have hrev : (sIdx.rev : ℕ) = 2 * r - 1 - (s - 1) := by
          have := Fin.val_rev sIdx; dsimp [sIdx] at *; omega
        dsimp [sIdx]; omega
      have hMono : orderStat y sIdx ≤ orderStat y sIdx.rev := orderStat_monotone y hleIdx
      have hDiv : orderStat y sIdx / orderStat y sIdx.rev ≤ 1 :=
        (div_le_one (orderStat_pos hy sIdx.rev)).mpr hMono
      exact le_trans hBr hDiv
  refine ⟨?_, hUpper, hLower⟩
  by_cases hcase : r + 1 ≤ s
  · simp [dualDistortion, hUpper hcase]
  · have hle : s ≤ r := by omega
    simp [dualDistortion, (hLower hle).1]

/-! ### 4. Theorem 8: Odd-Parity Support Characterization and Median Uniqueness -/

/-- Self-reciprocal monotone test vector `(M⁻¹ · 1_r, 1, M · 1_r)` on `Fin (2 * r + 1)`. -/
noncomputable def oddSelfRecipVec (r : ℕ) (M : ℝ) : Fin (2 * r + 1) → ℝ :=
  fun j => if (j : ℕ) < r then M⁻¹ else if (j : ℕ) = r then 1 else M

lemma isPosVec_oddSelfRecipVec (r : ℕ) {M : ℝ} (hM : 0 < M) :
    IsPosVec (oddSelfRecipVec r M) := by
  intro j
  unfold oddSelfRecipVec
  split_ifs
  · exact inv_pos.mpr hM
  · exact zero_lt_one
  · exact hM

lemma orderStat_oddSelfRecipVec (r : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    orderStat (oddSelfRecipVec r M) = oddSelfRecipVec r M := by
  apply orderStat_eq_of_monotone
  intro j₁ j₂ h12
  have h12' : (j₁ : ℕ) ≤ (j₂ : ℕ) := h12
  have hMinv : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  unfold oddSelfRecipVec
  split_ifs with h1 h2 h2 h3 h3 <;> try linarith
  all_goals omega

lemma invVec_oddSelfRecipVec_perm (r : ℕ) {M : ℝ} (_hM : M ≠ 0) :
    invVec (oddSelfRecipVec r M) = oddSelfRecipVec r M ∘ Fin.revPerm := by
  ext j
  simp only [invVec, oddSelfRecipVec, Function.comp_apply, Fin.revPerm_apply]
  have hrev : (j.rev : ℕ) = 2 * r - (j : ℕ) := by
    have := Fin.val_rev j; omega
  have hjlt : (j : ℕ) < 2 * r + 1 := j.isLt
  split_ifs with h1 h2 h2 h3 h3
  · omega
  · omega
  · simp
  · omega
  · simp
  · omega
  · rfl
  · omega
  · omega

/-- Theorem 8 (`lEstimator_odd_support_and_median_uniqueness`, L-Estimator Odd-Parity Support Characterization and Median Uniqueness). -/
theorem lEstimator_odd_support_and_median_uniqueness {r : ℕ} (hr : 1 ≤ r)
    {w : Fin (2 * r + 1) → ℝ} (hw : IsProbSimplex w) :
    (dualDistortion (lEstimator w) < ⊤ ↔ maxSupportOne w = r + 1) ∧
    (maxSupportOne w = r + 1 ↔
      0 < w ⟨r, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1))⟩ ∧
        ∀ j : Fin (2 * r + 1), r < (j : ℕ) → w j = 0) ∧
    (r + 2 ≤ maxSupportOne w → dualityUpper (lEstimator w) = ⊤) ∧
    (maxSupportOne w ≤ r → dualityLower (lEstimator w) = ⊤) ∧
    (maxSupportOne w = r + 1 →
      dualityUpper (lEstimator w) = 1 ∧
      dualityLower (lEstimator w) = ENNReal.ofReal
        (((w ⟨r, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1))⟩) ^ 2)⁻¹) ∧
      dualDistortion (lEstimator w) = ENNReal.ofReal
        (((w ⟨r, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1))⟩) ^ 2)⁻¹)) ∧
    (dualDistortion (lEstimator w) = 1 ↔
      w = Pi.single
        (⟨r, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1))⟩ : Fin (2 * r + 1)) 1) ∧
    ¬ IsConcaveOnPos (lEstimator (Pi.single
      (⟨r, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1))⟩ : Fin (2 * r + 1))
      (1 : ℝ))) := by
  obtain ⟨hs1, hsn, hpos, _⟩ := maxSupportOne_spec hw
  set s := maxSupportOne w
  set sIdx : Fin (2 * r + 1) := ⟨s - 1, by omega⟩
  have hsIdx : (sIdx : ℕ) + 1 = maxSupportOne w := by dsimp [sIdx, s]; omega
  set midIdx : Fin (2 * r + 1) := ⟨r, by omega⟩
  have hEquiv : s = r + 1 ↔ 0 < w midIdx ∧ ∀ j : Fin (2 * r + 1), r < (j : ℕ) → w j = 0 := by
    rw [maxSupportOne_eq_iff hw (s := r + 1) (by omega) (by omega)]
    have hIdxEq : (⟨r + 1 - 1, by omega⟩ : Fin (2 * r + 1)) = midIdx := Fin.ext rfl
    rw [hIdxEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => h2 j (by omega)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => h2 j (by omega)⟩
  have hHigh : r + 2 ≤ s → dualityUpper (lEstimator w) = ⊤ := by
    intro hs
    apply dualityUpper_eq_top_of_unbounded
    intro B
    set M : ℝ := max 2 (B / (w sIdx) ^ 2 + 1)
    have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_left _ _)
    have hMpos : 0 < M := by linarith
    refine ⟨dropVec (2 * r + 1) (r + 1) M, isPosVec_dropVec (by omega) hMpos, ?_⟩
    have hBr := (lEstimator_product_bracket hw hsIdx
      (isPosVec_dropVec (n := 2 * r + 1) (k := r + 1) (by omega) hMpos)).1
    have hOS1 : orderStat (dropVec (2 * r + 1) (r + 1) M) sIdx = M := by
      rw [orderStat_dropVec_of_one_le (by omega) hM1]
      unfold dropVec
      have hcond : ¬ ((sIdx : ℕ) < 2 * r + 1 - (r + 1)) := by dsimp [sIdx]; omega
      simp only [hcond, ↓reduceIte]
    have hOS2 : orderStat (dropVec (2 * r + 1) (r + 1) M) sIdx.rev = 1 := by
      rw [orderStat_dropVec_of_one_le (by omega) hM1]
      unfold dropVec
      have hrev : (sIdx.rev : ℕ) = 2 * r - (s - 1) := by
        have := Fin.val_rev sIdx; dsimp [sIdx] at *; omega
      have hcond : (sIdx.rev : ℕ) < 2 * r + 1 - (r + 1) := by omega
      simp only [hcond, ↓reduceIte]
    rw [hOS1, hOS2, div_one] at hBr
    have hw2pos : 0 < (w sIdx) ^ 2 := sq_pos_of_pos hpos
    have hMge : B / (w sIdx) ^ 2 + 1 ≤ M := le_max_right _ _
    have hB : B ≤ (w sIdx) ^ 2 * M := by
      have := mul_le_mul_of_nonneg_left hMge hw2pos.le
      have hmul : (w sIdx) ^ 2 * (B / (w sIdx) ^ 2 + 1) = B + (w sIdx) ^ 2 := by
        field_simp
      linarith
    exact le_trans hB hBr
  have hLow : s ≤ r → dualityLower (lEstimator w) = ⊤ := by
    intro hs
    apply dualityLower_eq_top_of_inf_zero (lEstimator_isYieldAggregator hw).1
    intro ε hε
    set M : ℝ := max 2 (ε⁻¹ + 1)
    have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_left _ _)
    have hMpos : 0 < M := by linarith
    refine ⟨dropVec (2 * r + 1) (r + 1) M, isPosVec_dropVec (by omega) hMpos, ?_⟩
    have hBr := (lEstimator_product_bracket hw hsIdx
      (isPosVec_dropVec (n := 2 * r + 1) (k := r + 1) (by omega) hMpos)).2
    have hOS1 : orderStat (dropVec (2 * r + 1) (r + 1) M) sIdx = 1 := by
      rw [orderStat_dropVec_of_one_le (by omega) hM1]
      unfold dropVec
      have hcond : (sIdx : ℕ) < 2 * r + 1 - (r + 1) := by dsimp [sIdx]; omega
      simp only [hcond, ↓reduceIte]
    have hOS2 : orderStat (dropVec (2 * r + 1) (r + 1) M) sIdx.rev = M := by
      rw [orderStat_dropVec_of_one_le (by omega) hM1]
      unfold dropVec
      have hrev : (sIdx.rev : ℕ) = 2 * r - (s - 1) := by
        have := Fin.val_rev sIdx; dsimp [sIdx] at *; omega
      have hcond : ¬ ((sIdx.rev : ℕ) < 2 * r + 1 - (r + 1)) := by omega
      simp only [hcond, ↓reduceIte]
    rw [hOS1, hOS2] at hBr
    have hMinv : 1 / M ≤ ε := by
      have h1 : ε⁻¹ < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      rw [one_div]
      have := inv_anti₀ (inv_pos.mpr hε) h1.le
      simpa using this
    exact le_trans hBr hMinv
  have hExact : s = r + 1 →
      dualityUpper (lEstimator w) = 1 ∧
      dualityLower (lEstimator w) = ENNReal.ofReal (((w midIdx) ^ 2)⁻¹) ∧
      dualDistortion (lEstimator w) = ENNReal.ofReal (((w midIdx) ^ 2)⁻¹) := by
    intro hs
    have ⟨hwMidPos, hwZeroGt⟩ := hEquiv.mp hs
    have hMidSupp : (midIdx : ℕ) + 1 = maxSupportOne w := by dsimp [midIdx]; omega
    have hMidRev : midIdx.rev = midIdx := by
      ext; have := Fin.val_rev midIdx; dsimp [midIdx] at *; omega
    have hU : dualityUpper (lEstimator w) = 1 := by
      apply dualityUpper_eq_one_of_le_one (lEstimator_isYieldAggregator hw).2.2.2.2
      intro y hy
      have hBr := (lEstimator_product_bracket hw hMidSupp hy).2
      rw [hMidRev, div_self (orderStat_pos hy midIdx).ne'] at hBr
      exact hBr
    have hL_le : dualityLower (lEstimator w) ≤ ENNReal.ofReal (((w midIdx) ^ 2)⁻¹) := by
      refine iSup₂_le fun y hy => ?_
      have hBr := (lEstimator_product_bracket hw hMidSupp hy).1
      rw [hMidRev, div_self (orderStat_pos hy midIdx).ne', mul_one] at hBr
      have hw2pos : 0 < (w midIdx) ^ 2 := sq_pos_of_pos hwMidPos
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ hw2pos hBr)
    have hL_ge : ENNReal.ofReal (((w midIdx) ^ 2)⁻¹) ≤ dualityLower (lEstimator w) := by
      have hwMidLe1 : w midIdx ≤ 1 := by
        have := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ midIdx)
        linarith [hw.2]
      have hSumLt : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r), w j =
          1 - w midIdx := by
        have hSplit : ∑ j : Fin (2 * r + 1), w j =
            (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r), w j) +
            w midIdx := by
          have hSub : ∀ j : Fin (2 * r + 1), w j =
              (if (j : ℕ) < r then w j else 0) + (if j = midIdx then w j else 0) := by
            intro j
            by_cases hlt : (j : ℕ) < r
            · have hne : j ≠ midIdx := by intro h; subst h; simp [midIdx] at hlt
              simp [hlt, hne]
            · by_cases heq : j = midIdx
              · subst heq; simp [midIdx]
              · have hgt : r < (j : ℕ) := by
                  have : (j : ℕ) ≠ r := fun h => heq (by ext; exact h)
                  omega
                simp [hlt, heq, hwZeroGt j hgt]
          calc ∑ j : Fin (2 * r + 1), w j
              = ∑ j : Fin (2 * r + 1),
                  ((if (j : ℕ) < r then w j else 0) + (if j = midIdx then w j else 0)) :=
                Finset.sum_congr rfl fun j _ => hSub j
            _ = (∑ j : Fin (2 * r + 1), if (j : ℕ) < r then w j else 0) +
                (∑ j : Fin (2 * r + 1), if j = midIdx then w j else 0) :=
                Finset.sum_add_distrib
            _ = (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r), w j) +
                w midIdx := by
                rw [Finset.sum_filter, Finset.sum_ite_eq']
                simp
        linarith [hw.2]
      have hEval : ∀ M : ℝ, 1 ≤ M →
          lEstimator w (oddSelfRecipVec r M) = w midIdx + (1 - w midIdx) * M⁻¹ := by
        intro M hM
        unfold lEstimator
        rw [orderStat_oddSelfRecipVec r hM]
        have hTerm : ∀ j : Fin (2 * r + 1), w j * oddSelfRecipVec r M j =
            (if (j : ℕ) < r then w j * M⁻¹ else 0) + (if j = midIdx then w j else 0) := by
          intro j
          unfold oddSelfRecipVec
          by_cases hlt : (j : ℕ) < r
          · have hne : j ≠ midIdx := by intro h; subst h; simp [midIdx] at hlt
            simp [hlt, hne]
          · by_cases heq : j = midIdx
            · subst heq; simp [midIdx]
            · have hgt : r < (j : ℕ) := by
                have : (j : ℕ) ≠ r := fun h => heq (by ext; exact h)
                omega
              have hneR : (j : ℕ) ≠ r := by omega
              simp [hlt, heq, hneR, hwZeroGt j hgt]
        calc ∑ j : Fin (2 * r + 1), w j * oddSelfRecipVec r M j
            = ∑ j : Fin (2 * r + 1),
                ((if (j : ℕ) < r then w j * M⁻¹ else 0) + (if j = midIdx then w j else 0)) :=
              Finset.sum_congr rfl fun j _ => hTerm j
          _ = (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r), w j * M⁻¹) +
              w midIdx := by
              rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_ite_eq']
              simp
          _ = (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r), w j) * M⁻¹ +
              w midIdx := by rw [← Finset.sum_mul]
          _ = w midIdx + (1 - w midIdx) * M⁻¹ := by rw [hSumLt]; ring
      have hFin : dualityLower (lEstimator w) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL_le
      rw [← ENNReal.ofReal_toReal hFin]
      apply ENNReal.ofReal_le_ofReal
      by_contra hlt
      push Not at hlt
      set c : ℝ := (dualityLower (lEstimator w)).toReal
      have hc_pos : 0 < c := by
        have h1 := dualityLower_ge_of_pos (ψ := lEstimator w) (lEstimator_isYieldAggregator hw).1 (isPosVec_onesVec (2 * r + 1))
        have hN : lEstimator w (onesVec (2 * r + 1)) = 1 :=
          (lEstimator_isYieldAggregator hw).2.2.2.2
        have h2 : (1 : ℝ≥0∞) ≤ dualityLower (lEstimator w) := by
          simpa [invVec_onesVec, hN] using h1
        have h3 := ENNReal.toReal_mono hFin h2
        simp at h3
        linarith
      have hcInv_gt : (w midIdx) ^ 2 < c⁻¹ := by
        have := inv_strictAnti₀ hc_pos hlt
        simpa using this
      set t : ℝ := Real.sqrt (c⁻¹)
      have ht_gt : w midIdx < t := by
        have hsq : w midIdx ^ 2 < t ^ 2 := by
          rw [Real.sq_sqrt (inv_nonneg.mpr hc_pos.le)]
          exact hcInv_gt
        nlinarith [Real.sqrt_nonneg c⁻¹]
      set δ : ℝ := (t - w midIdx) / 2
      have hδpos : 0 < δ := by dsimp [δ]; linarith
      set M : ℝ := max 1 ((1 - w midIdx) / δ + 1)
      have hM1 : 1 ≤ M := le_max_left _ _
      have hMpos : 0 < M := by linarith
      have hValLt : w midIdx + (1 - w midIdx) * M⁻¹ < t := by
        have hMgt : (1 - w midIdx) / δ < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hTerm : (1 - w midIdx) * M⁻¹ ≤ δ := by
          rw [mul_inv_le_iff₀ hMpos]
          have h1 : 1 - w midIdx ≤ δ * M := by
            have := (div_lt_iff₀ hδpos).mp hMgt
            linarith
          linarith
        dsimp [δ] at hTerm ⊢
        linarith
      have hZPos : IsPosVec (oddSelfRecipVec r M) := isPosVec_oddSelfRecipVec r hMpos
      have hSymInv : lEstimator w (invVec (oddSelfRecipVec r M)) =
          lEstimator w (oddSelfRecipVec r M) := by
        rw [invVec_oddSelfRecipVec_perm r hMpos.ne']
        exact (lEstimator_isYieldAggregator hw).2.1 Fin.revPerm (oddSelfRecipVec r M) hZPos
      have hProd : lEstimator w (oddSelfRecipVec r M) *
          lEstimator w (invVec (oddSelfRecipVec r M)) =
          (w midIdx + (1 - w midIdx) * M⁻¹) ^ 2 := by
        rw [hSymInv, hEval M hM1, sq]
      have hProdPos : 0 < (w midIdx + (1 - w midIdx) * M⁻¹) ^ 2 := by
        have : 0 < w midIdx + (1 - w midIdx) * M⁻¹ := by
          have : 0 ≤ (1 - w midIdx) * M⁻¹ := mul_nonneg (by linarith) (inv_nonneg.mpr hMpos.le)
          linarith
        positivity
      have hProdLt : (w midIdx + (1 - w midIdx) * M⁻¹) ^ 2 < c⁻¹ := by
        have hnonneg : 0 ≤ w midIdx + (1 - w midIdx) * M⁻¹ := by
          have : 0 ≤ (1 - w midIdx) * M⁻¹ := mul_nonneg (by linarith) (inv_nonneg.mpr hMpos.le)
          linarith
        have hsq : (w midIdx + (1 - w midIdx) * M⁻¹) ^ 2 < t ^ 2 := by nlinarith
        rwa [Real.sq_sqrt (inv_nonneg.mpr hc_pos.le)] at hsq
      have hInvGt : c < ((w midIdx + (1 - w midIdx) * M⁻¹) ^ 2)⁻¹ := by
        have := inv_strictAnti₀ hProdPos hProdLt
        simpa using this
      have hLeC : ((w midIdx + (1 - w midIdx) * M⁻¹) ^ 2)⁻¹ ≤ c := by
        have h1 := dualityLower_ge_of_pos (ψ := lEstimator w) (lEstimator_isYieldAggregator hw).1 hZPos
        rw [hProd] at h1
        have h2 := ENNReal.toReal_mono hFin h1
        rwa [ENNReal.toReal_ofReal (inv_nonneg.mpr hProdPos.le)] at h2
      linarith
    have hL : dualityLower (lEstimator w) = ENNReal.ofReal (((w midIdx) ^ 2)⁻¹) :=
      le_antisymm hL_le hL_ge
    have hOneLe : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (((w midIdx) ^ 2)⁻¹) := by
      have hwMidLe1 : w midIdx ≤ 1 := by
        have := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ midIdx)
        linarith [hw.2]
      have hsqLe1 : (w midIdx) ^ 2 ≤ 1 := by nlinarith
      have h1le : 1 ≤ ((w midIdx) ^ 2)⁻¹ := one_le_inv₀ (sq_pos_of_pos hwMidPos) |>.mpr hsqLe1
      simpa using ENNReal.ofReal_le_ofReal h1le
    refine ⟨hU, hL, ?_⟩
    rw [dualDistortion, hU, hL, max_eq_right hOneLe]
  have hFinIff : dualDistortion (lEstimator w) < ⊤ ↔ s = r + 1 := by
    constructor
    · intro hlt
      by_contra hne
      have hcases : s ≤ r ∨ r + 2 ≤ s := by omega
      rcases hcases with hlo | hhi
      · have htop : dualDistortion (lEstimator w) = ⊤ := by simp [dualDistortion, hLow hlo]
        exact (lt_irrefl ⊤) (htop ▸ hlt)
      · have htop : dualDistortion (lEstimator w) = ⊤ := by simp [dualDistortion, hHigh hhi]
        exact (lt_irrefl ⊤) (htop ▸ hlt)
    · intro hs
      rw [(hExact hs).2.2]
      exact ENNReal.ofReal_lt_top
  have hMedUniq : dualDistortion (lEstimator w) = 1 ↔ w = Pi.single midIdx 1 := by
    constructor
    · intro h1
      have hlt : dualDistortion (lEstimator w) < ⊤ := by rw [h1]; exact ENNReal.one_lt_top
      have hs : s = r + 1 := hFinIff.mp hlt
      have hD := (hExact hs).2.2
      rw [h1] at hD
      have hwMidPos := (hEquiv.mp hs).1
      have hsqInv : ((w midIdx) ^ 2)⁻¹ = 1 := by
        have h := congrArg ENNReal.toReal hD.symm
        rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at h
        exact h
      have hwMid1 : w midIdx = 1 := by
        have hsq1 : (w midIdx) ^ 2 = 1 := by
          have := congrArg Inv.inv hsqInv
          simpa using this
        nlinarith
      ext j
      by_cases hj : j = midIdx
      · subst hj; simp [hwMid1]
      · simp only [Pi.single_eq_of_ne hj]
        have hErase : ∑ k ∈ Finset.univ.erase midIdx, w k = 0 := by
          have h := Finset.add_sum_erase Finset.univ w (Finset.mem_univ midIdx)
          linarith [hw.2]
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hw.1 k)).mp hErase j
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    · intro hwEq
      have hs : s = r + 1 := by
        rw [hEquiv, hwEq]
        refine ⟨by simp, fun j hj => ?_⟩
        have hne : j ≠ midIdx := by intro h; subst h; simp [midIdx] at hj
        simp [Pi.single_eq_of_ne hne]
      rw [(hExact hs).2.2, hwEq]
      simp
  have hNotConcave : ¬ IsConcaveOnPos (lEstimator (Pi.single midIdx (1 : ℝ))) := by
    intro hC
    set wMed : Fin (2 * r + 1) → ℝ := Pi.single midIdx (1 : ℝ)
    set u : Fin (2 * r + 1) → ℝ := fun j => if (j : ℕ) < r then 1 / 2 else 1
    set v : Fin (2 * r + 1) → ℝ := fun j => if (j : ℕ) < r + 1 then 1 else 1 / 2
    have huPos : IsPosVec u := fun j => by unfold u; split_ifs <;> norm_num
    have hvPos : IsPosVec v := fun j => by unfold v; split_ifs <;> norm_num
    have huMono : Monotone u := by
      intro j₁ j₂ h12
      have h12' : (j₁ : ℕ) ≤ (j₂ : ℕ) := h12
      unfold u
      split_ifs with h1 h2 h2
      · exact le_rfl
      · norm_num
      · omega
      · exact le_rfl
    have hvPerm : v ∘ Fin.revPerm = u := by
      ext j
      simp only [Function.comp_apply, Fin.revPerm_apply, v, u]
      have hrev : (j.rev : ℕ) = 2 * r - (j : ℕ) := by have := Fin.val_rev j; omega
      have hjlt : (j : ℕ) < 2 * r + 1 := j.isLt
      split_ifs with h1 h2 h2 <;> first | rfl | omega
    have hMedU : lEstimator wMed u = 1 := by
      unfold lEstimator
      rw [orderStat_eq_of_monotone huMono]
      have : ∑ j : Fin (2 * r + 1), wMed j * u j = u midIdx := by
        rw [Finset.sum_eq_single midIdx]
        · simp [wMed]
        · intro b _ hb; simp [wMed, Pi.single_eq_of_ne hb]
        · intro h; exact absurd (Finset.mem_univ midIdx) h
      rw [this]; simp [u, midIdx]
    have hMedV : lEstimator wMed v = 1 := by
      have hOV : orderStat v = u := by
        rw [← orderStat_comp_perm v Fin.revPerm, hvPerm, orderStat_eq_of_monotone huMono]
      unfold lEstimator
      rw [hOV]
      have : ∑ j : Fin (2 * r + 1), wMed j * u j = u midIdx := by
        rw [Finset.sum_eq_single midIdx]
        · simp [wMed]
        · intro b _ hb; simp [wMed, Pi.single_eq_of_ne hb]
        · intro h; exact absurd (Finset.mem_univ midIdx) h
      rw [this]; simp [u, midIdx]
    set m : Fin (2 * r + 1) → ℝ := fun j => (1 / 2 : ℝ) * u j + (1 - 1 / 2) * v j
    have hmVal : ∀ j : Fin (2 * r + 1), m j = if j = midIdx then 1 else 3 / 4 := by
      intro j
      dsimp [m, u, v]
      by_cases h1 : (j : ℕ) < r
      · have hne : j ≠ midIdx := by intro h; subst h; simp [midIdx] at h1
        have h2 : (j : ℕ) < r + 1 := by omega
        simp [h1, h2, hne]; norm_num
      · by_cases h2 : j = midIdx
        · subst h2; simp [midIdx]
        · have hgt : r < (j : ℕ) := by
            have : (j : ℕ) ≠ r := fun h => h2 (by ext; exact h)
            omega
          have h3 : ¬ ((j : ℕ) < r + 1) := by omega
          simp [h1, h2, h3]; norm_num
    set mSorted : Fin (2 * r + 1) → ℝ := fun j => if j = Fin.last (2 * r) then 1 else 3 / 4
    have hmSortedMono : Monotone mSorted := by
      intro j₁ j₂ h12
      dsimp [mSorted]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; exact h2 (le_antisymm (Fin.le_last j₂) (h1 ▸ h12))
      · norm_num
      · exact le_rfl
    have hmPerm : mSorted = m ∘ Equiv.swap midIdx (Fin.last (2 * r)) := by
      ext j
      simp only [Function.comp_apply, mSorted, hmVal]
      by_cases hj : j = Fin.last (2 * r)
      · subst hj; simp
      · by_cases hjm : j = midIdx
        · subst hjm
          have hne : midIdx ≠ Fin.last (2 * r) := by
            intro h; have := congrArg Fin.val h; simp [midIdx, Fin.last] at this; omega
          simp [hne, hne.symm]
        · simp [hj, Equiv.swap_apply_of_ne_of_ne hjm hj, hjm]
    have hOM : orderStat m = mSorted := by
      rw [← orderStat_comp_perm m (Equiv.swap midIdx (Fin.last (2 * r))), ← hmPerm,
        orderStat_eq_of_monotone hmSortedMono]
    have hMedM : lEstimator wMed m = 3 / 4 := by
      unfold lEstimator
      rw [hOM]
      have : ∑ j : Fin (2 * r + 1), wMed j * mSorted j = mSorted midIdx := by
        rw [Finset.sum_eq_single midIdx]
        · simp [wMed]
        · intro b _ hb; simp [wMed, Pi.single_eq_of_ne hb]
        · intro h; exact absurd (Finset.mem_univ midIdx) h
      rw [this]
      have hne : midIdx ≠ Fin.last (2 * r) := by
        intro h; have := congrArg Fin.val h; simp [midIdx, Fin.last] at this; omega
      simp [mSorted, hne]
    have hStep := hC (1 / 2) u v (by norm_num) (by norm_num) huPos hvPos
    change (1 / 2 : ℝ) * lEstimator wMed u + (1 - 1 / 2) * lEstimator wMed v ≤
      lEstimator wMed m at hStep
    rw [hMedU, hMedV, hMedM] at hStep
    norm_num at hStep
  exact ⟨hFinIff, hEquiv, hHigh, hLow, hExact, hMedUniq, hNotConcave⟩

/-! ### 5. Theorem 9: Coherent-OWA Concavity Characterization and Minimax Duality -/

lemma exists_adjacent_lt_of_not_antitone {n : ℕ} {w : Fin n → ℝ} (h : ¬ Antitone w) :
    ∃ (k : ℕ) (hk : k + 1 < n), w ⟨k, by omega⟩ < w ⟨k + 1, hk⟩ := by
  by_contra hall
  push Not at hall
  apply h
  intro i j hij
  have hstep : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d < n), w ⟨a + d, ha⟩ ≤ w ⟨a, by omega⟩ := by
    intro d
    induction d with
    | zero => intro a ha; exact le_rfl
    | succ d ih =>
      intro a ha
      have h1 : w ⟨a + d + 1, by omega⟩ ≤ w ⟨a + d, by omega⟩ := hall (a + d) (by omega)
      have h2 : w ⟨a + d, by omega⟩ ≤ w ⟨a, by omega⟩ := ih a (by omega)
      exact le_trans h1 h2
  have hle := hstep ((j : ℕ) - (i : ℕ)) (i : ℕ) (by omega)
  have hEqJ : (⟨(i : ℕ) + ((j : ℕ) - (i : ℕ)), by omega⟩ : Fin n) = j := by ext; dsimp; omega
  have hEqI : (⟨(i : ℕ), by omega⟩ : Fin n) = i := by ext; rfl
  rwa [hEqJ, hEqI] at hle

/-- Theorem 9 (`coherent_owa_concavity_and_minimax_duality`, Coherent-OWA Sharp Minimax Duality Constant). -/
theorem coherent_owa_concavity_and_minimax_duality :
    (∀ (n : ℕ), 1 ≤ n → ∀ w : Fin n → ℝ, IsProbSimplex w →
      (IsConcaveOnPos (lEstimator w) ↔ Antitone w)) ∧
    (∀ (r : ℕ), 1 ≤ r →
      IsConcaveYieldAggregator (cvar (2 * r + 1) (r + 1)) ∧
      dualDistortion (cvar (2 * r + 1) (r + 1)) = ENNReal.ofReal (((r : ℝ) + 1) ^ 2) ∧
      ∀ w : Fin (2 * r + 1) → ℝ, IsProbSimplex w → IsConcaveOnPos (lEstimator w) →
        ENNReal.ofReal (((r : ℝ) + 1) ^ 2) ≤ dualDistortion (lEstimator w) ∧
        (dualDistortion (lEstimator w) = ENNReal.ofReal (((r : ℝ) + 1) ^ 2) ↔
          w = cvarWeights (2 * r + 1) (r + 1))) := by
  have hChar : ∀ (n : ℕ), 1 ≤ n → ∀ w : Fin n → ℝ, IsProbSimplex w →
      (IsConcaveOnPos (lEstimator w) ↔ Antitone w) := by
    intro n _ w _
    constructor
    · intro hC
      by_contra hNotAnti
      obtain ⟨k, hk, hlt⟩ := exists_adjacent_lt_of_not_antitone hNotAnti
      set idxK : Fin n := ⟨k, by omega⟩
      set idxK1 : Fin n := ⟨k + 1, hk⟩
      set u : Fin n → ℝ := fun j => if (j : ℕ) ≤ k then 1 else 2
      set v : Fin n → ℝ := u ∘ Equiv.swap idxK idxK1
      have huPos : IsPosVec u := fun j => by unfold u; split_ifs <;> norm_num
      have hvPos : IsPosVec v := isPosVec_comp_perm huPos (Equiv.swap idxK idxK1)
      have huMono : Monotone u := by
        intro j₁ j₂ h12
        have h12' : (j₁ : ℕ) ≤ (j₂ : ℕ) := h12
        unfold u
        split_ifs with h1 h2 h2
        · exact le_rfl
        · norm_num
        · omega
        · exact le_rfl
      have hOU : orderStat u = u := orderStat_eq_of_monotone huMono
      have hOV : orderStat v = u := by
        rw [orderStat_comp_perm, hOU]
      set m : Fin n → ℝ := fun j => (1 / 2 : ℝ) * u j + (1 - 1 / 2) * v j
      have hmVal : ∀ j : Fin n, m j =
          if (j : ℕ) < k then 1 else if (j : ℕ) ≤ k + 1 then 3 / 2 else 2 := by
        intro j
        dsimp [m, v]
        by_cases hjk : j = idxK
        · subst hjk
          simp only [Equiv.swap_apply_left, u, idxK, idxK1]
          have h2 : k ≤ k + 1 := by omega
          have h3 : ¬ (k + 1 ≤ k) := by omega
          simp [h2, h3]; norm_num
        · by_cases hjk1 : j = idxK1
          · subst hjk1
            simp only [Equiv.swap_apply_right, u, idxK, idxK1]
            have h1 : ¬ (k + 1 < k) := by omega
            have h3 : ¬ (k + 1 ≤ k) := by omega
            simp [h1, h3]; norm_num
          · rw [Equiv.swap_apply_of_ne_of_ne hjk hjk1]
            have hneK : (j : ℕ) ≠ k := fun h => hjk (by ext; exact h)
            have hneK1 : (j : ℕ) ≠ k + 1 := fun h => hjk1 (by ext; exact h)
            dsimp [u]
            by_cases hltK : (j : ℕ) < k
            · have hleK : (j : ℕ) ≤ k := by omega
              simp [hltK, hleK]
            · have hgtK : ¬ ((j : ℕ) ≤ k) := by omega
              have hgtK1 : ¬ ((j : ℕ) ≤ k + 1) := by omega
              simp [hltK, hgtK, hgtK1]; ring
      have hmMono : Monotone m := by
        intro j₁ j₂ h12
        have h12' : (j₁ : ℕ) ≤ (j₂ : ℕ) := h12
        rw [hmVal j₁, hmVal j₂]
        split_ifs with h1 h2 h2 h3 h3 <;> try norm_num
        all_goals omega
      have hOM : orderStat m = m := orderStat_eq_of_monotone hmMono
      have hStep := hC (1 / 2) u v (by norm_num) (by norm_num) huPos hvPos
      change (1 / 2 : ℝ) * lEstimator w u + (1 - 1 / 2) * lEstimator w v ≤ lEstimator w m at hStep
      have hDiff : lEstimator w m - ((1 / 2 : ℝ) * lEstimator w u + (1 - 1 / 2) * lEstimator w v) =
          (1 / 2 : ℝ) * (w idxK - w idxK1) := by
        have hUV : lEstimator w v = lEstimator w u := by
          unfold lEstimator; rw [hOV, hOU]
        rw [hUV]
        unfold lEstimator
        rw [hOM, hOU]
        have hLHS : (∑ j : Fin n, w j * m j) -
            ((1 / 2 : ℝ) * (∑ j : Fin n, w j * u j) + (1 - 1 / 2) * (∑ j : Fin n, w j * u j)) =
            ∑ j : Fin n, w j * (m j - u j) := by
          have : (1 / 2 : ℝ) * (∑ j : Fin n, w j * u j) +
              (1 - 1 / 2) * (∑ j : Fin n, w j * u j) = ∑ j : Fin n, w j * u j := by ring
          rw [this, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hLHS]
        have hZero : ∀ j : Fin n, j ≠ idxK → j ≠ idxK1 → w j * (m j - u j) = 0 := by
          intro j h1 h2
          rw [hmVal j]
          have hneK : (j : ℕ) ≠ k := fun h => h1 (by ext; exact h)
          have hneK1 : (j : ℕ) ≠ k + 1 := fun h => h2 (by ext; exact h)
          dsimp [u]
          by_cases hltK : (j : ℕ) < k
          · have hleK : (j : ℕ) ≤ k := by omega
            simp [hltK, hleK]
          · have hgtK : ¬ ((j : ℕ) ≤ k) := by omega
            have hgtK1 : ¬ ((j : ℕ) ≤ k + 1) := by omega
            simp [hltK, hgtK, hgtK1]
        have hNe : idxK ≠ idxK1 := by
          intro h; have := congrArg Fin.val h; dsimp [idxK, idxK1] at this; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxK),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hNe.symm, Finset.mem_univ idxK1⟩)]
        have hRest : ∑ x ∈ (Finset.univ.erase idxK).erase idxK1, w x * (m x - u x) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hx1 : x ≠ idxK1 := (Finset.mem_erase.mp hx).1
          have hx2 : x ≠ idxK := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          exact hZero x hx2 hx1
        rw [hRest, add_zero, hmVal idxK, hmVal idxK1]
        dsimp [u, idxK, idxK1]
        have h2 : k ≤ k + 1 := by omega
        have h3 : ¬ (k + 1 < k) := by omega
        have h4 : ¬ (k + 1 ≤ k) := by omega
        simp [h2, h3, h4]
        ring
      linarith
    · exact isConcaveOnPos_lEstimator_of_antitone
  refine ⟨hChar, ?_⟩
  intro r hr
  have hCvarEq : cvar (2 * r + 1) (r + 1) = lEstimator (cvarWeights (2 * r + 1) (r + 1)) :=
    funext (cvar_eq_lEstimator (by omega) (by omega))
  have hCvarSimp : IsProbSimplex (cvarWeights (2 * r + 1) (r + 1)) :=
    cvarWeights_isProbSimplex (by omega) (by omega)
  have hCvarSupp : maxSupportOne (cvarWeights (2 * r + 1) (r + 1)) = r + 1 := by
    rw [maxSupportOne_eq_iff hCvarSimp (by omega) (by omega)]
    refine ⟨?_, ?_⟩
    · simp [cvarWeights]; positivity
    · intro j hj
      have : ¬ ((j : ℕ) < r + 1) := by omega
      simp [cvarWeights, this]
  have hCvarT2 := lEstimator_odd_support_and_median_uniqueness hr hCvarSimp
  have hCvarDual : dualDistortion (cvar (2 * r + 1) (r + 1)) =
      ENNReal.ofReal (((r : ℝ) + 1) ^ 2) := by
    rw [hCvarEq, (hCvarT2.2.2.2.2.1 hCvarSupp).2.2]
    congr 1
    simp only [cvarWeights, Nat.lt_add_one, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    rw [inv_pow, inv_inv]
  refine ⟨cvar_isConcaveYieldAggregator (by omega) (by omega), hCvarDual, ?_⟩
  intro w hw hC
  have hAnti : Antitone w := (hChar (2 * r + 1) (by omega) w hw).mp hC
  have hT2 := lEstimator_odd_support_and_median_uniqueness hr hw
  by_cases hs : maxSupportOne w = r + 1
  · have hD := (hT2.2.2.2.2.1 hs).2.2
    have ⟨hwMidPos, hwZeroGt⟩ := hT2.2.1.mp hs
    set midIdx : Fin (2 * r + 1) := ⟨r, by omega⟩
    have hLeSum : ((r : ℝ) + 1) * w midIdx ≤ 1 := by
      have hSub : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r + 1), w j = 1 := by
        rw [← hw.2, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with h
        · rfl
        · exact (hwZeroGt j (by omega)).symm
      have hCard : (Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r + 1)).card = r + 1 := by
        have hEq : Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r + 1) =
            Finset.univ.image (fun i : Fin (r + 1) => (⟨i.val, by omega⟩ : Fin (2 * r + 1))) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
          · rintro ⟨i, rfl⟩; exact i.isLt
        rw [hEq, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      have hTerm : ∀ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r + 1),
          w midIdx ≤ w j := by
        intro j hj
        have hle : j ≤ midIdx := by
          have := (Finset.mem_filter.mp hj).2
          change (j : ℕ) ≤ r; omega
        exact hAnti hle
      calc ((r : ℝ) + 1) * w midIdx
          = ((Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r + 1)).card : ℝ) *
              w midIdx := by rw [hCard]; push_cast; ring
        _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r + 1), w midIdx := by
              simp
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r + 1), w j :=
              Finset.sum_le_sum hTerm
        _ = 1 := hSub
    have hr1pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hwLe : w midIdx ≤ ((r : ℝ) + 1)⁻¹ := by
      rw [le_inv_comm₀ hwMidPos hr1pos]
      have h1 := mul_le_mul_of_nonneg_right hLeSum (inv_nonneg.mpr hwMidPos.le)
      simpa [mul_assoc, mul_inv_cancel₀ hwMidPos.ne'] using h1
    have hSqGe : ((r : ℝ) + 1) ^ 2 ≤ ((w midIdx) ^ 2)⁻¹ := by
      have hsqLe : (w midIdx) ^ 2 ≤ (((r : ℝ) + 1) ^ 2)⁻¹ := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ hwMidPos.le hwLe 2
      have := inv_anti₀ (sq_pos_of_pos hwMidPos) hsqLe
      simpa using this
    rw [hD]
    constructor
    · exact ENNReal.ofReal_le_ofReal hSqGe
    · constructor
      · intro hEq
        have hRealEq : ((w midIdx) ^ 2)⁻¹ = ((r : ℝ) + 1) ^ 2 := by
          have := congrArg ENNReal.toReal hEq
          rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at this
        have hwEq : w midIdx = ((r : ℝ) + 1)⁻¹ := by
          have hsqEq : (w midIdx) ^ 2 = (((r : ℝ) + 1)⁻¹) ^ 2 := by
            rw [inv_pow]
            have := congrArg Inv.inv hRealEq
            simpa using this
          nlinarith [inv_pos.mpr hr1pos]
        have hSub : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r + 1),
            (w j - ((r : ℝ) + 1)⁻¹) = 0 := by
          have hCard : (Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r + 1)).card = r + 1 := by
            have hEq' : Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r + 1) =
                Finset.univ.image (fun i : Fin (r + 1) => (⟨i.val, by omega⟩ : Fin (2 * r + 1))) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
              · rintro ⟨i, rfl⟩; exact i.isLt
            rw [hEq', Finset.card_image_of_injective]
            · simp
            · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
          have hSum1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r + 1), w j = 1 := by
            rw [← hw.2, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with h
            · rfl
            · exact (hwZeroGt j (by omega)).symm
          rw [Finset.sum_sub_distrib, hSum1, Finset.sum_const, hCard, nsmul_eq_mul]
          push_cast
          field_simp
          ring
        have hNonneg : ∀ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r + 1),
            0 ≤ w j - ((r : ℝ) + 1)⁻¹ := by
          intro j hj
          have hle : j ≤ midIdx := by
            have := (Finset.mem_filter.mp hj).2
            change (j : ℕ) ≤ r; omega
          linarith [hAnti hle]
        ext j
        unfold cvarWeights
        split_ifs with hlt
        · have hjMem : j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => (j : ℕ) < r + 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hSub j hjMem
          push_cast
          linarith
        · exact hwZeroGt j (by omega)
      · intro hweq
        subst hweq
        rw [← hCvarEq, hCvarDual] at hD
        exact hD.symm
  · have hTop : dualDistortion (lEstimator w) = ⊤ := by
      by_contra hne
      exact hs (hT2.1.mp (lt_top_iff_ne_top.mpr hne))
    rw [hTop]
    refine ⟨le_top, ?_⟩
    constructor
    · intro hEq
      exact absurd hEq.symm ENNReal.ofReal_ne_top
    · intro hweq
      exfalso
      exact hs (hweq ▸ hCvarSupp)

end DualityConcavityMultipleAggregators
