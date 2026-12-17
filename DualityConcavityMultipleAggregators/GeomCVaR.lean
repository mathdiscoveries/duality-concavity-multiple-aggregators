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
# Even-`n` Geometric-CVaR Wall-Breaker and General Half-Sample Impossibility (`DualityConcavityMultipleAggregators.GeomCVaR`)

Pure-kernel proofs of:
- Theorem 10 (`geomCVaR_even_wall_breaker`): even-`n` Geometric-CVaR concave yield aggregator,
  exact duality constants `D_+ = 1`, `D_- = Δ_dual = r(r + 1) = n(n + 2)/4`, and exact `k`-peer
  zero-earnings survival curve.
- General half-sample impossibility helper (`half_sample_impossibility_general`) used in Theorem 12.
-/

@[expose] public section

namespace DualityConcavityMultipleAggregators

open scoped ENNReal

/-! ### 1. Cauchy-Schwarz Superadditivity and Self-Reciprocal Sequence Helpers -/

lemma sqrt_mul_superadditive {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a * b) + Real.sqrt (c * d) ≤ Real.sqrt ((a + c) * (b + d)) := by
  have h1 : 0 ≤ Real.sqrt (a * b) + Real.sqrt (c * d) := by positivity
  rw [← Real.sqrt_sq h1]
  apply Real.sqrt_le_sqrt
  have hsq1 : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
  have hsq2 : Real.sqrt (c * d) ^ 2 = c * d := Real.sq_sqrt (mul_nonneg hc hd)
  have hAMGM : 2 * (Real.sqrt (a * b) * Real.sqrt (c * d)) ≤ a * d + b * c := by
    have hProd : Real.sqrt (a * b) * Real.sqrt (c * d) =
        Real.sqrt (a * d) * Real.sqrt (b * c) := by
      rw [← Real.sqrt_mul (mul_nonneg ha hb), ← Real.sqrt_mul (mul_nonneg ha hd)]
      congr 1; ring
    rw [hProd]
    have hsq : 0 ≤ (Real.sqrt (a * d) - Real.sqrt (b * c)) ^ 2 := sq_nonneg _
    have h3 : Real.sqrt (a * d) ^ 2 = a * d := Real.sq_sqrt (mul_nonneg ha hd)
    have h4 : Real.sqrt (b * c) ^ 2 = b * c := Real.sq_sqrt (mul_nonneg hb hc)
    nlinarith
  nlinarith

/-- Self-reciprocal monotone test vector `(M⁻² · 1_{r - 1}, M⁻¹, M, M² · 1_{r - 1})` on `Fin (2 * r)`. -/
noncomputable def evenSelfRecipVec (r : ℕ) (M : ℝ) : Fin (2 * r) → ℝ :=
  fun j =>
    if (j : ℕ) < r - 1 then M⁻¹ ^ 2
    else if (j : ℕ) = r - 1 then M⁻¹
    else if (j : ℕ) = r then M
    else M ^ 2

lemma isPosVec_evenSelfRecipVec (r : ℕ) {M : ℝ} (hM : 0 < M) :
    IsPosVec (evenSelfRecipVec r M) := by
  intro j
  unfold evenSelfRecipVec
  split_ifs <;> positivity

lemma orderStat_evenSelfRecipVec (r : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    orderStat (evenSelfRecipVec r M) = evenSelfRecipVec r M := by
  apply orderStat_eq_of_monotone
  intro j₁ j₂ h12
  have h12' : (j₁ : ℕ) ≤ (j₂ : ℕ) := h12
  have hMinv : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have hMinvPos : 0 ≤ M⁻¹ := inv_nonneg.mpr (by linarith)
  have hMinvSq : M⁻¹ ^ 2 ≤ M⁻¹ := by nlinarith
  have hMSq : M ≤ M ^ 2 := by nlinarith
  unfold evenSelfRecipVec
  split_ifs with h1 h2 h2 h3 h3 h4 h4 h5 h5 <;> try nlinarith
  all_goals omega

lemma invVec_evenSelfRecipVec_perm {r : ℕ} (hr : 1 ≤ r) {M : ℝ} (_hM : M ≠ 0) :
    invVec (evenSelfRecipVec r M) = evenSelfRecipVec r M ∘ Fin.revPerm := by
  ext j
  simp only [invVec, evenSelfRecipVec, Function.comp_apply, Fin.revPerm_apply]
  have hrev : (j.rev : ℕ) = 2 * r - 1 - (j : ℕ) := by have := Fin.val_rev j; omega
  have hjlt : (j : ℕ) < 2 * r := j.isLt
  split_ifs with h1 h2 h2 h3 h3 h4 h4 h5 h5 <;> try omega
  · simp [inv_pow]
  · simp
  · simp
  · rw [inv_pow]

lemma cvar_dropVec_of_le_one {n m k : ℕ} (_hm1 : 1 ≤ m) (hmn : m ≤ n) (hkn : k ≤ n)
    {ε : ℝ} (hε : ε ≤ 1) :
    cvar n m (dropVec n k ε) = ((min k m : ℕ) : ℝ) * ε / (m : ℝ) +
      (((m - k : ℕ) : ℝ) / (m : ℝ)) := by
  unfold cvar
  have hOS : ∀ j : Fin n, orderStat (dropVec n k ε) j = if (j : ℕ) < k then ε else 1 := fun j =>
    orderStat_dropVec_of_le_one hkn hε j
  rw [Finset.sum_congr rfl fun j _ => hOS j]
  have hSplit :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < m),
        (if (j : ℕ) < k then ε else (1 : ℝ)) =
      ((min k m : ℕ) : ℝ) * ε + ((m - k : ℕ) : ℝ) := by
    rw [Finset.sum_ite]
    have hCard1 : ((Finset.univ.filter (fun j : Fin n => (j : ℕ) < m)).filter
        (fun j : Fin n => (j : ℕ) < k)).card = min k m := by
      have hEq : (Finset.univ.filter (fun j : Fin n => (j : ℕ) < m)).filter
          (fun j : Fin n => (j : ℕ) < k) =
          Finset.univ.image (fun i : Fin (min k m) => (⟨i.val, by omega⟩ : Fin n)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨j.val, by omega⟩, rfl⟩
        · rintro ⟨i, rfl⟩; have hi := i.isLt; exact ⟨by dsimp; omega, by dsimp; omega⟩
      rw [hEq, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    have hCard2 : ((Finset.univ.filter (fun j : Fin n => (j : ℕ) < m)).filter
        (fun j : Fin n => k ≤ (j : ℕ))).card = m - k := by
      have hEq : (Finset.univ.filter (fun j : Fin n => (j : ℕ) < m)).filter
          (fun j : Fin n => k ≤ (j : ℕ)) =
          Finset.univ.image (fun i : Fin (m - k) => (⟨k + i.val, by omega⟩ : Fin n)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨j.val - k, by omega⟩, by ext; dsimp; omega⟩
        · rintro ⟨i, rfl⟩; have hi := i.isLt; exact ⟨by dsimp; omega, by dsimp; omega⟩
      rw [hEq, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
    have hNotEq : (Finset.univ.filter (fun j : Fin n => (j : ℕ) < m)).filter
        (fun j : Fin n => ¬ (j : ℕ) < k) =
        (Finset.univ.filter (fun j : Fin n => (j : ℕ) < m)).filter
        (fun j : Fin n => k ≤ (j : ℕ)) := by
      ext j; simp only [Finset.mem_filter, not_lt]
    rw [hNotEq, Finset.sum_const, Finset.sum_const, hCard1, hCard2, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  rw [hSplit, mul_add, inv_mul_eq_div, inv_mul_eq_div]

/-! ### 2. Theorem 10: Even-`n` Geometric-CVaR Wall-Breaker -/

/-- Theorem 10 (`geomCVaR_even_wall_breaker`, Even-`n` Geometric-CVaR Wall-Breaker). -/
theorem geomCVaR_even_wall_breaker {r : ℕ} (hr : 1 ≤ r) :
    IsConcaveYieldAggregator (geomCVaR r) ∧
    dualityUpper (geomCVaR r) = 1 ∧
    dualityLower (geomCVaR r) = ENNReal.ofReal ((r : ℝ) * ((r : ℝ) + 1)) ∧
    dualDistortion (geomCVaR r) = ENNReal.ofReal ((r : ℝ) * ((r : ℝ) + 1)) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 * r →
      survivalFactor (geomCVaR r) k =
        if k ≤ r - 1 then
          Real.sqrt ((((r : ℝ) - (k : ℝ)) * ((r : ℝ) + 1 - (k : ℝ))) /
            ((r : ℝ) * ((r : ℝ) + 1)))
        else 0) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ r - 1 → 0 < survivalFactor (geomCVaR r) k) := by
  have hCr := cvar_isConcaveYieldAggregator (n := 2 * r) (m := r) (by omega) (by omega)
  have hCr1 := cvar_isConcaveYieldAggregator (n := 2 * r) (m := r + 1) (by omega) (by omega)
  -- Part 1: Concave yield aggregator
  have hPos : IsPosMap (geomCVaR r) := fun y hy =>
    Real.sqrt_pos.mpr (mul_pos (hCr.1.1 y hy) (hCr1.1.1 y hy))
  have hSym : IsSymmetric (geomCVaR r) := fun π y hy => by
    unfold geomCVaR
    rw [hCr.1.2.1 π y hy, hCr1.1.2.1 π y hy]
  have hHom : IsPosHomog (geomCVaR r) := fun c y hc hy => by
    unfold geomCVaR
    rw [hCr.1.2.2.1 c y hc hy, hCr1.1.2.2.1 c y hc hy]
    have h1 : c * cvar (2 * r) r y * (c * cvar (2 * r) (r + 1) y) =
        c ^ 2 * (cvar (2 * r) r y * cvar (2 * r) (r + 1) y) := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hMono : IsMonotoneOnPos (geomCVaR r) := fun y z hy hz hle => by
    unfold geomCVaR
    apply Real.sqrt_le_sqrt
    exact mul_le_mul (hCr.1.2.2.2.1 y z hy hz hle) (hCr1.1.2.2.2.1 y z hy hz hle)
      (hCr1.1.1 y hy).le (hCr.1.1 z hz).le
  have hNorm : IsNormalized (geomCVaR r) := by
    unfold IsNormalized geomCVaR
    rw [hCr.1.2.2.2.2, hCr1.1.2.2.2.2]
    norm_num
  have hSup : IsSuperadditiveOnPos (geomCVaR r) := fun u v hu hv => by
    unfold geomCVaR
    have hSu := isSuperadditiveOnPos_of_concave_homog hCr.1.2.2.1 hCr.2 u v hu hv
    have hSv := isSuperadditiveOnPos_of_concave_homog hCr1.1.2.2.1 hCr1.2 u v hu hv
    have hCS := sqrt_mul_superadditive (hCr.1.1 u hu).le (hCr1.1.1 u hu).le
      (hCr.1.1 v hv).le (hCr1.1.1 v hv).le
    refine le_trans hCS (Real.sqrt_le_sqrt ?_)
    exact mul_le_mul hSu hSv (add_nonneg (hCr1.1.1 u hu).le (hCr1.1.1 v hv).le)
      (hCr.1.1 _ (isPosVec_add hu hv)).le
  have hConc : IsConcaveOnPos (geomCVaR r) := isConcaveOnPos_of_superadditive_homog hHom hSup
  have hAgg : IsConcaveYieldAggregator (geomCVaR r) := ⟨⟨hPos, hSym, hHom, hMono, hNorm⟩, hConc⟩
  -- Part 2: Exact duality constants
  have hBracket : ∀ y : Fin (2 * r) → ℝ, IsPosVec y →
      ((r : ℝ) * ((r : ℝ) + 1))⁻¹ ≤ geomCVaR r y * geomCVaR r (invVec y) ∧
      geomCVaR r y * geomCVaR r (invVec y) ≤ 1 := by
    intro y hy
    set idx1 : Fin (2 * r) := ⟨r - 1, by omega⟩
    set idx2 : Fin (2 * r) := ⟨r, by omega⟩
    have hC1_bounds : ∀ z : Fin (2 * r) → ℝ, IsPosVec z →
        orderStat z idx1 / (r : ℝ) ≤ cvar (2 * r) r z ∧ cvar (2 * r) r z ≤ orderStat z idx1 := by
      intro z hz
      have hCard : (Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r)).card = r := by
        have hEq : Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r) =
            Finset.univ.image (fun i : Fin r => (⟨i.val, by omega⟩ : Fin (2 * r))) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
          · rintro ⟨i, rfl⟩; exact i.isLt
        rw [hEq, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      unfold cvar
      constructor
      · rw [div_eq_inv_mul]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hrPos.le)
        exact Finset.single_le_sum (fun j _ => (orderStat_pos hz j).le)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ idx1, by dsimp [idx1]; omega⟩)
      · calc (r : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r), orderStat z j
            ≤ (r : ℝ)⁻¹ * ∑ _j ∈ Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r),
                orderStat z idx1 := by
              apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hrPos.le)
              refine Finset.sum_le_sum fun j hj => ?_
              have hle : j ≤ idx1 := by
                have := (Finset.mem_filter.mp hj).2
                change (j : ℕ) ≤ r - 1; omega
              exact orderStat_monotone z hle
          _ = orderStat z idx1 := by
              rw [Finset.sum_const, hCard, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hrPos.ne', one_mul]
    have hC2_bounds : ∀ z : Fin (2 * r) → ℝ, IsPosVec z →
        orderStat z idx2 / ((r : ℝ) + 1) ≤ cvar (2 * r) (r + 1) z ∧
        cvar (2 * r) (r + 1) z ≤ orderStat z idx2 := by
      intro z hz
      have hCard : (Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r + 1)).card = r + 1 := by
        have hEq : Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r + 1) =
            Finset.univ.image (fun i : Fin (r + 1) => (⟨i.val, by omega⟩ : Fin (2 * r))) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
          · rintro ⟨i, rfl⟩; exact i.isLt
        rw [hEq, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      have hr1Pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      unfold cvar
      push_cast
      constructor
      · rw [div_eq_inv_mul]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr1Pos.le)
        exact Finset.single_le_sum (fun j _ => (orderStat_pos hz j).le)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ idx2, by dsimp [idx2]; omega⟩)
      · calc ((r : ℝ) + 1)⁻¹ *
              ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r + 1), orderStat z j
            ≤ ((r : ℝ) + 1)⁻¹ *
              ∑ _j ∈ Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r + 1), orderStat z idx2 := by
              apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr1Pos.le)
              refine Finset.sum_le_sum fun j hj => ?_
              have hle : j ≤ idx2 := by
                have := (Finset.mem_filter.mp hj).2
                change (j : ℕ) ≤ r; omega
              exact orderStat_monotone z hle
          _ = orderStat z idx2 := by
              rw [Finset.sum_const, hCard, nsmul_eq_mul]
              push_cast
              rw [← mul_assoc, inv_mul_cancel₀ hr1Pos.ne', one_mul]
    have hY1 := hC1_bounds y hy
    have hY2 := hC2_bounds y hy
    have hI1 := hC1_bounds (invVec y) (isPosVec_invVec hy)
    have hI2 := hC2_bounds (invVec y) (isPosVec_invVec hy)
    have hRev1 : idx1.rev = idx2 := by
      ext; have := Fin.val_rev idx1; dsimp [idx1, idx2] at *; omega
    have hRev2 : idx2.rev = idx1 := by
      ext; have := Fin.val_rev idx2; dsimp [idx1, idx2] at *; omega
    have hOSInv1 : orderStat (invVec y) idx1 = (orderStat y idx2)⁻¹ := by
      rw [congr_fun (orderStat_invVec hy) idx1, hRev1]
    have hOSInv2 : orderStat (invVec y) idx2 = (orderStat y idx1)⁻¹ := by
      rw [congr_fun (orderStat_invVec hy) idx2, hRev2]
    rw [hOSInv1] at hI1
    rw [hOSInv2] at hI2
    have ha : 0 < orderStat y idx1 := orderStat_pos hy idx1
    have hb : 0 < orderStat y idx2 := orderStat_pos hy idx2
    have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr1Pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    unfold geomCVaR
    rw [← Real.sqrt_mul (mul_nonneg (hCr.1.1 y hy).le (hCr1.1.1 y hy).le)]
    constructor
    · rw [← Real.sqrt_sq (inv_nonneg.mpr (mul_nonneg hrPos.le hr1Pos.le))]
      apply Real.sqrt_le_sqrt
      have hL1 : orderStat y idx1 / (r : ℝ) * (orderStat y idx2 / ((r : ℝ) + 1)) ≤
          cvar (2 * r) r y * cvar (2 * r) (r + 1) y :=
        mul_le_mul hY1.1 hY2.1 (by positivity) (hCr.1.1 y hy).le
      have hL2 : (orderStat y idx2)⁻¹ / (r : ℝ) * ((orderStat y idx1)⁻¹ / ((r : ℝ) + 1)) ≤
          cvar (2 * r) r (invVec y) * cvar (2 * r) (r + 1) (invVec y) :=
        mul_le_mul hI1.1 hI2.1 (by positivity) (hCr.1.1 _ (isPosVec_invVec hy)).le
      have hProdEq :
          (orderStat y idx1 / (r : ℝ) * (orderStat y idx2 / ((r : ℝ) + 1))) *
          ((orderStat y idx2)⁻¹ / (r : ℝ) * ((orderStat y idx1)⁻¹ / ((r : ℝ) + 1))) =
          ((r : ℝ) * ((r : ℝ) + 1))⁻¹ ^ 2 := by
        field_simp
      calc ((r : ℝ) * ((r : ℝ) + 1))⁻¹ ^ 2
          = (orderStat y idx1 / (r : ℝ) * (orderStat y idx2 / ((r : ℝ) + 1))) *
            ((orderStat y idx2)⁻¹ / (r : ℝ) * ((orderStat y idx1)⁻¹ / ((r : ℝ) + 1))) := hProdEq.symm
        _ ≤ (cvar (2 * r) r y * cvar (2 * r) (r + 1) y) *
            (cvar (2 * r) r (invVec y) * cvar (2 * r) (r + 1) (invVec y)) :=
            mul_le_mul hL1 hL2 (by positivity) (mul_nonneg (hCr.1.1 y hy).le (hCr1.1.1 y hy).le)
    · conv_rhs => rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      have hU1 : cvar (2 * r) r y * cvar (2 * r) (r + 1) y ≤ orderStat y idx1 * orderStat y idx2 :=
        mul_le_mul hY1.2 hY2.2 (hCr1.1.1 y hy).le ha.le
      have hU2 : cvar (2 * r) r (invVec y) * cvar (2 * r) (r + 1) (invVec y) ≤
          (orderStat y idx2)⁻¹ * (orderStat y idx1)⁻¹ :=
        mul_le_mul hI1.2 hI2.2 (hCr1.1.1 _ (isPosVec_invVec hy)).le (inv_nonneg.mpr hb.le)
      have hProdEq : (orderStat y idx1 * orderStat y idx2) *
          ((orderStat y idx2)⁻¹ * (orderStat y idx1)⁻¹) = 1 := by
        field_simp
      calc (cvar (2 * r) r y * cvar (2 * r) (r + 1) y) *
            (cvar (2 * r) r (invVec y) * cvar (2 * r) (r + 1) (invVec y))
          ≤ (orderStat y idx1 * orderStat y idx2) * ((orderStat y idx2)⁻¹ * (orderStat y idx1)⁻¹) :=
            mul_le_mul hU1 hU2 (mul_nonneg (hCr.1.1 _ (isPosVec_invVec hy)).le
              (hCr1.1.1 _ (isPosVec_invVec hy)).le) (mul_nonneg ha.le hb.le)
        _ = 1 := hProdEq
  have hUpper : dualityUpper (geomCVaR r) = 1 :=
    dualityUpper_eq_one_of_le_one hNorm (fun y hy => (hBracket y hy).2)
  have hLower_le : dualityLower (geomCVaR r) ≤ ENNReal.ofReal ((r : ℝ) * ((r : ℝ) + 1)) := by
    refine iSup₂_le fun y hy => ?_
    have hrPos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) + 1) := by positivity
    have hInv := inv_anti₀ (inv_pos.mpr hrPos) (hBracket y hy).1
    rw [inv_inv] at hInv
    exact ENNReal.ofReal_le_ofReal hInv
  have hLower_ge : ENNReal.ofReal ((r : ℝ) * ((r : ℝ) + 1)) ≤ dualityLower (geomCVaR r) := by
    have hFin : dualityLower (geomCVaR r) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLower_le
    rw [← ENNReal.ofReal_toReal hFin]
    apply ENNReal.ofReal_le_ofReal
    set c : ℝ := (dualityLower (geomCVaR r)).toReal
    have hr1Pos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) + 1) := by positivity
    have hEval : ∀ M : ℝ, 1 ≤ M →
        geomCVaR r (evenSelfRecipVec r M) * geomCVaR r (invVec (evenSelfRecipVec r M)) =
        (1 + ((r : ℝ) - 1) * M⁻¹) * (1 + M⁻¹ ^ 2 + ((r : ℝ) - 1) * M⁻¹ ^ 3) /
          ((r : ℝ) * ((r : ℝ) + 1)) := by
      intro M hM
      have hMpos : 0 < M := by linarith
      have hZPos : IsPosVec (evenSelfRecipVec r M) := isPosVec_evenSelfRecipVec r hMpos
      have hSymInv : geomCVaR r (invVec (evenSelfRecipVec r M)) =
          geomCVaR r (evenSelfRecipVec r M) := by
        rw [invVec_evenSelfRecipVec_perm hr hMpos.ne']
        exact hSym Fin.revPerm _ hZPos
      rw [hSymInv]
      unfold geomCVaR
      rw [Real.mul_self_sqrt (mul_nonneg (hCr.1.1 _ hZPos).le (hCr1.1.1 _ hZPos).le)]
      have hCrVal : cvar (2 * r) r (evenSelfRecipVec r M) =
          (((r : ℝ) - 1) * M⁻¹ ^ 2 + M⁻¹) / (r : ℝ) := by
        unfold cvar
        rw [orderStat_evenSelfRecipVec r hM]
        have hCard : (Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r - 1)).card = r - 1 := by
          have hEq : Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r - 1) =
              Finset.univ.image (fun i : Fin (r - 1) => (⟨i.val, by omega⟩ : Fin (2 * r))) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
            · rintro ⟨i, rfl⟩; exact i.isLt
          rw [hEq, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        set S : Finset (Fin (2 * r)) := Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r)
        set idx1 : Fin (2 * r) := ⟨r - 1, by omega⟩
        have hMem1 : idx1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [idx1]; omega⟩
        have hErase : S.erase idx1 = Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r - 1) := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S]
          constructor
          · rintro ⟨hne, hlt⟩
            have : (j : ℕ) ≠ r - 1 := fun h => hne (by ext; exact h)
            omega
          · intro hlt
            refine ⟨fun h => by have := congrArg Fin.val h; dsimp [idx1] at this; omega, by omega⟩
        rw [← Finset.add_sum_erase S _ hMem1, hErase]
        have hRest : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r - 1),
            evenSelfRecipVec r M j = (((r - 1 : ℕ) : ℝ)) * M⁻¹ ^ 2 := by
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r - 1),
                evenSelfRecipVec r M j
              = ∑ _j ∈ Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r - 1), M⁻¹ ^ 2 := by
                refine Finset.sum_congr rfl fun j hj => ?_
                simp [evenSelfRecipVec, (Finset.mem_filter.mp hj).2]
            _ = (((r - 1 : ℕ) : ℝ)) * M⁻¹ ^ 2 := by simp [hCard]
        have hAt1 : evenSelfRecipVec r M idx1 = M⁻¹ := by
          simp [evenSelfRecipVec, idx1]
        rw [hRest, hAt1, Nat.cast_sub hr, Nat.cast_one]
        rw [inv_mul_eq_div]; ring
      have hCr1Val : cvar (2 * r) (r + 1) (evenSelfRecipVec r M) =
          (((r : ℝ) - 1) * M⁻¹ ^ 2 + M⁻¹ + M) / ((r : ℝ) + 1) := by
        unfold cvar
        rw [orderStat_evenSelfRecipVec r hM]
        set S1 : Finset (Fin (2 * r)) := Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r + 1)
        set idx2 : Fin (2 * r) := ⟨r, by omega⟩
        have hMem2 : idx2 ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [idx2]; omega⟩
        have hErase2 : S1.erase idx2 = Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r) := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S1]
          constructor
          · rintro ⟨hne, hlt⟩
            have : (j : ℕ) ≠ r := fun h => hne (by ext; exact h)
            omega
          · intro hlt
            refine ⟨fun h => by have := congrArg Fin.val h; dsimp [idx2] at this; omega, by omega⟩
        rw [← Finset.add_sum_erase S1 _ hMem2, hErase2]
        have hAt2 : evenSelfRecipVec r M idx2 = M := by
          have h1 : ¬ (r < r - 1) := by omega
          have h2 : ¬ (r = r - 1) := by omega
          simp [evenSelfRecipVec, idx2, h1, h2]
        have hSumR : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r) => (j : ℕ) < r),
            evenSelfRecipVec r M j = ((r : ℝ) - 1) * M⁻¹ ^ 2 + M⁻¹ := by
          have h := hCrVal
          unfold cvar at h
          rw [orderStat_evenSelfRecipVec r hM] at h
          have hrNe : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h2 := congrArg (fun x => (r : ℝ) * x) h
          rwa [← mul_assoc, mul_inv_cancel₀ hrNe, one_mul, mul_div_cancel₀ _ hrNe] at h2
        rw [hAt2, hSumR]
        push_cast
        rw [inv_mul_eq_div]; ring
      rw [hCrVal, hCr1Val]
      have hMne : M ≠ 0 := hMpos.ne'
      have hrNe : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr1Ne : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    by_contra hlt
    push Not at hlt
    have hcPos : 0 < c := by
      have h1 := dualityLower_ge_of_pos (ψ := geomCVaR r) hPos (isPosVec_onesVec (2 * r))
      have hN' : geomCVaR r (onesVec (2 * r)) = 1 := hNorm
      have h2 : (1 : ℝ≥0∞) ≤ dualityLower (geomCVaR r) := by
        simpa [invVec_onesVec, hN'] using h1
      have h3 := ENNReal.toReal_mono hFin h2
      simp at h3
      linarith
    set ratio : ℝ := (r : ℝ) * ((r : ℝ) + 1) / c
    have hRatioGt1 : 1 < ratio := (one_lt_div hcPos).mpr hlt
    set t : ℝ := min 1 ((ratio - 1) / 4)
    have htPos : 0 < t := lt_min zero_lt_one (by linarith)
    have htLe1 : t ≤ 1 := min_le_left _ _
    have htLeR : t ≤ (ratio - 1) / 4 := min_le_right _ _
    set δ : ℝ := t / (r : ℝ)
    have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hδPos : 0 < δ := div_pos htPos hrPos
    set M : ℝ := max 1 (δ⁻¹ + 1)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hMpos : 0 < M := by linarith
    have hMinvLt : M⁻¹ < δ := by
      have h1 : δ⁻¹ < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have := inv_strictAnti₀ (inv_pos.mpr hδPos) h1
      simpa using this
    have hMinvLe1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    have hMinvSq : M⁻¹ ^ 2 ≤ M⁻¹ := by nlinarith [inv_nonneg.mpr hMpos.le]
    have hMinvCu : M⁻¹ ^ 3 ≤ M⁻¹ := by nlinarith [inv_nonneg.mpr hMpos.le]
    have hrGe1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    have hrδ : (r : ℝ) * δ = t := mul_div_cancel₀ t hrPos.ne'
    have hF1 : 1 + ((r : ℝ) - 1) * M⁻¹ ≤ 1 + t := by
      rw [← hrδ]
      nlinarith [inv_nonneg.mpr hMpos.le]
    have hF2 : 1 + M⁻¹ ^ 2 + ((r : ℝ) - 1) * M⁻¹ ^ 3 ≤ 1 + t := by
      rw [← hrδ]
      nlinarith [inv_nonneg.mpr hMpos.le]
    have h2pos : 0 ≤ 1 + M⁻¹ ^ 2 + ((r : ℝ) - 1) * M⁻¹ ^ 3 := by
      have : 0 ≤ ((r : ℝ) - 1) * M⁻¹ ^ 3 := mul_nonneg (by linarith) (by positivity)
      have : 0 ≤ M⁻¹ ^ 2 := sq_nonneg _
      linarith
    have hProdLt : (1 + ((r : ℝ) - 1) * M⁻¹) * (1 + M⁻¹ ^ 2 + ((r : ℝ) - 1) * M⁻¹ ^ 3) < ratio := by
      have hMul : (1 + ((r : ℝ) - 1) * M⁻¹) * (1 + M⁻¹ ^ 2 + ((r : ℝ) - 1) * M⁻¹ ^ 3) ≤
          (1 + t) * (1 + t) := mul_le_mul hF1 hF2 h2pos (by linarith)
      have hSq : (1 + t) * (1 + t) < ratio := by nlinarith
      exact lt_of_le_of_lt hMul hSq
    have hZPos : IsPosVec (evenSelfRecipVec r M) := isPosVec_evenSelfRecipVec r hMpos
    have hVal := hEval M hM1
    have hProdPos : 0 < geomCVaR r (evenSelfRecipVec r M) *
        geomCVaR r (invVec (evenSelfRecipVec r M)) :=
      mul_pos (hPos _ hZPos) (hPos _ (isPosVec_invVec hZPos))
    have hValLt : geomCVaR r (evenSelfRecipVec r M) *
        geomCVaR r (invVec (evenSelfRecipVec r M)) < c⁻¹ := by
      rw [hVal, div_lt_iff₀ hr1Pos]
      have hEq : c⁻¹ * ((r : ℝ) * ((r : ℝ) + 1)) = ratio := by
        dsimp [ratio]; rw [div_eq_inv_mul, mul_comm]
      linarith
    have hInvGt : c < (geomCVaR r (evenSelfRecipVec r M) *
        geomCVaR r (invVec (evenSelfRecipVec r M)))⁻¹ := by
      have := inv_strictAnti₀ hProdPos hValLt
      simpa using this
    have hLeC : (geomCVaR r (evenSelfRecipVec r M) *
        geomCVaR r (invVec (evenSelfRecipVec r M)))⁻¹ ≤ c := by
      have h1 := dualityLower_ge_of_pos (ψ := geomCVaR r) hPos hZPos
      have h2 := ENNReal.toReal_mono hFin h1
      rwa [ENNReal.toReal_ofReal (inv_nonneg.mpr hProdPos.le)] at h2
    linarith
  have hLower : dualityLower (geomCVaR r) = ENNReal.ofReal ((r : ℝ) * ((r : ℝ) + 1)) :=
    le_antisymm hLower_le hLower_ge
  have hOneLe : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((r : ℝ) * ((r : ℝ) + 1)) := by
    have hge1 : (1 : ℝ) ≤ (r : ℝ) * ((r : ℝ) + 1) := by
      have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      nlinarith
    simpa using ENNReal.ofReal_le_ofReal hge1
  have hDist : dualDistortion (geomCVaR r) = ENNReal.ofReal ((r : ℝ) * ((r : ℝ) + 1)) := by
    rw [dualDistortion, hUpper, hLower, max_eq_right hOneLe]
  -- Part 3: Exact k-peer zero-earnings survival factors
  have hSurv : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * r →
      survivalFactor (geomCVaR r) k =
        if k ≤ r - 1 then
          Real.sqrt ((((r : ℝ) - (k : ℝ)) * ((r : ℝ) + 1 - (k : ℝ))) /
            ((r : ℝ) * ((r : ℝ) + 1)))
        else 0 := by
    intro k hk1 hkn
    split_ifs with hkr
    · set c : ℝ := Real.sqrt ((((r : ℝ) - (k : ℝ)) * ((r : ℝ) + 1 - (k : ℝ))) /
          ((r : ℝ) * ((r : ℝ) + 1)))
      apply survivalFactor_eq_of_tendsto_ge hkn c
      · intro ε hε
        by_cases hε1 : ε ≤ 1
        · unfold geomCVaR
          rw [cvar_dropVec_of_le_one (by omega) (by omega) hkn hε1,
            cvar_dropVec_of_le_one (by omega) (by omega) hkn hε1]
          apply Real.sqrt_le_sqrt
          have hSub1 : ((r - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
          have hSub2 : ((r + 1 - k : ℕ) : ℝ) = (r : ℝ) + 1 - (k : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hSub1, hSub2, Nat.cast_add, Nat.cast_one]
          have h1 : ((r : ℝ) - (k : ℝ)) / (r : ℝ) ≤
              ((min k r : ℕ) : ℝ) * ε / (r : ℝ) + ((r : ℝ) - (k : ℝ)) / (r : ℝ) := by
            have : 0 ≤ ((min k r : ℕ) : ℝ) * ε / (r : ℝ) := by positivity
            linarith
          have h2 : ((r : ℝ) + 1 - (k : ℝ)) / ((r : ℝ) + 1) ≤
              ((min k (r + 1) : ℕ) : ℝ) * ε / ((r : ℝ) + 1) +
                ((r : ℝ) + 1 - (k : ℝ)) / ((r : ℝ) + 1) := by
            have : 0 ≤ ((min k (r + 1) : ℕ) : ℝ) * ε / ((r : ℝ) + 1) := by positivity
            linarith
          have hNonneg1 : 0 ≤ ((r : ℝ) - (k : ℝ)) / (r : ℝ) := by
            have : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (by omega)
            exact div_nonneg (by linarith) (Nat.cast_nonneg r)
          have hNonneg2 : 0 ≤ ((r : ℝ) + 1 - (k : ℝ)) / ((r : ℝ) + 1) := by
            have : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (by omega)
            exact div_nonneg (by linarith) (by positivity)
          calc (((r : ℝ) - (k : ℝ)) * ((r : ℝ) + 1 - (k : ℝ))) / ((r : ℝ) * ((r : ℝ) + 1))
              = (((r : ℝ) - (k : ℝ)) / (r : ℝ)) * (((r : ℝ) + 1 - (k : ℝ)) / ((r : ℝ) + 1)) := by
                rw [mul_div_mul_comm]
            _ ≤ _ := mul_le_mul h1 h2 hNonneg2 (le_trans hNonneg1 h1)
        · push Not at hε1
          have hge1 : 1 ≤ geomCVaR r (dropVec (2 * r) k ε) := by
            have hle : ∀ i : Fin (2 * r), onesVec (2 * r) i ≤ dropVec (2 * r) k ε i := by
              intro i; unfold onesVec dropVec; split_ifs; exact le_rfl; exact hε1.le
            have hN' : geomCVaR r (onesVec (2 * r)) = 1 := hNorm
            simpa [hN'] using hMono (onesVec (2 * r)) (dropVec (2 * r) k ε)
              (isPosVec_onesVec (2 * r)) (isPosVec_dropVec hkn hε) hle
          have hcLe1 : c ≤ 1 := by
            dsimp [c]
            conv_rhs => rw [← Real.sqrt_one]
            apply Real.sqrt_le_sqrt
            rw [div_le_one (by positivity)]
            have hkpos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have hkr' : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (by omega)
            nlinarith
          exact le_trans hcLe1 hge1
      · intro δ hδ
        set ε : ℝ := min (1 / 2) (δ ^ 2 / 4)
        have hεPos : 0 < ε := lt_min (by norm_num) (by positivity)
        have hεLe1 : ε ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
        refine ⟨ε, hεPos, ?_⟩
        unfold geomCVaR
        rw [cvar_dropVec_of_le_one (by omega) (by omega) hkn hεLe1,
          cvar_dropVec_of_le_one (by omega) (by omega) hkn hεLe1]
        have hSub1 : ((r - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        have hSub2 : ((r + 1 - k : ℕ) : ℝ) = (r : ℝ) + 1 - (k : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hMin1 : min k r = k := Nat.min_eq_left (by omega)
        have hMin2 : min k (r + 1) = k := Nat.min_eq_left (by omega)
        rw [hSub1, hSub2, hMin1, hMin2, Nat.cast_add, Nat.cast_one]
        have hkr' : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (by omega)
        have hBnd1 : (k : ℝ) * ε / (r : ℝ) ≤ ε := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
          nlinarith
        have hBnd2 : (k : ℝ) * ε / ((r : ℝ) + 1) ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        set a : ℝ := ((r : ℝ) - (k : ℝ)) / (r : ℝ)
        set b : ℝ := ((r : ℝ) + 1 - (k : ℝ)) / ((r : ℝ) + 1)
        have haLe1 : a ≤ 1 := by
          dsimp [a]; rw [div_le_one (Nat.cast_pos.mpr (by omega))]; linarith [Nat.cast_nonneg (α := ℝ) k]
        have hbLe1 : b ≤ 1 := by
          dsimp [b]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
        have haNonneg : 0 ≤ a := div_nonneg (by linarith) (Nat.cast_nonneg r)
        have hbNonneg : 0 ≤ b := div_nonneg (by linarith) (by positivity)
        have hProdLe : ((k : ℝ) * ε / (r : ℝ) + a) * ((k : ℝ) * ε / ((r : ℝ) + 1) + b) ≤
            a * b + 3 * ε := by
          have h1 : (k : ℝ) * ε / (r : ℝ) + a ≤ a + ε := by linarith
          have h2 : (k : ℝ) * ε / ((r : ℝ) + 1) + b ≤ b + ε := by linarith
          have h3 : ((k : ℝ) * ε / (r : ℝ) + a) * ((k : ℝ) * ε / ((r : ℝ) + 1) + b) ≤
              (a + ε) * (b + ε) :=
            mul_le_mul h1 h2 (by positivity) (by linarith)
          have h4 : (a + ε) * (b + ε) ≤ a * b + 3 * ε := by
            nlinarith [min_le_left (1 / 2 : ℝ) (δ ^ 2 / 4)]
          exact le_trans h3 h4
        have habEq : a * b =
            (((r : ℝ) - (k : ℝ)) * ((r : ℝ) + 1 - (k : ℝ))) / ((r : ℝ) * ((r : ℝ) + 1)) := by
          dsimp [a, b]; rw [mul_div_mul_comm]
        have hcSq : c ^ 2 = a * b := by
          dsimp [c]; rw [← habEq, Real.sq_sqrt (mul_nonneg haNonneg hbNonneg)]
        have hLtSq : a * b + 3 * ε < (c + δ) ^ 2 := by
          have hcNonneg : 0 ≤ c := Real.sqrt_nonneg _
          have hεδ : ε ≤ δ ^ 2 / 4 := min_le_right _ _
          nlinarith
        rw [← Real.sqrt_sq (by linarith [Real.sqrt_nonneg (((r : ℝ) - (k : ℝ)) *
          ((r : ℝ) + 1 - (k : ℝ)) / ((r : ℝ) * ((r : ℝ) + 1)))] : 0 ≤ c + δ)]
        exact Real.sqrt_lt_sqrt (by positivity) (lt_of_le_of_lt hProdLe hLtSq)
    · apply survivalFactor_eq_of_tendsto_ge hkn 0
      · intro ε hε; exact (hPos _ (isPosVec_dropVec hkn hε)).le
      · intro δ hδ
        set ε : ℝ := min (1 / 2) (δ ^ 2 / 2)
        have hεPos : 0 < ε := lt_min (by norm_num) (by positivity)
        have hεLe1 : ε ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
        refine ⟨ε, hεPos, ?_⟩
        unfold geomCVaR
        rw [cvar_dropVec_of_le_one (by omega) (by omega) hkn hεLe1]
        have hrk : r ≤ k := by omega
        have hSub0 : r - k = 0 := Nat.sub_eq_zero_of_le hrk
        have hMinR : min k r = r := Nat.min_eq_right hrk
        rw [hSub0, hMinR, Nat.cast_zero, zero_div, add_zero,
          mul_div_cancel_left₀ ε (Nat.cast_ne_zero.mpr (by omega))]
        have hC2Le1 : cvar (2 * r) (r + 1) (dropVec (2 * r) k ε) ≤ 1 := by
          have hle : ∀ i : Fin (2 * r), dropVec (2 * r) k ε i ≤ onesVec (2 * r) i := by
            intro i; unfold dropVec onesVec; split_ifs; exact le_rfl; exact hεLe1
          have hC1N : cvar (2 * r) (r + 1) (onesVec (2 * r)) = 1 := hCr1.1.2.2.2.2
          simpa [hC1N] using hCr1.1.2.2.2.1 _ _ (isPosVec_dropVec hkn hεPos)
            (isPosVec_onesVec (2 * r)) hle
        have hProdLt : ε * cvar (2 * r) (r + 1) (dropVec (2 * r) k ε) < δ ^ 2 := by
          have hεδ : ε ≤ δ ^ 2 / 2 := min_le_right _ _
          nlinarith
        rw [zero_add, ← Real.sqrt_sq hδ.le]
        exact Real.sqrt_lt_sqrt (mul_nonneg hεPos.le (hCr1.1.1 _ (isPosVec_dropVec hkn hεPos)).le) hProdLt
  have hSurvPos : ∀ k : ℕ, 1 ≤ k → k ≤ r - 1 → 0 < survivalFactor (geomCVaR r) k := by
    intro k hk1 hkr
    rw [hSurv k hk1 (by omega)]
    simp only [hkr, ↓reduceIte]
    apply Real.sqrt_pos.mpr
    have hlt1 : (k : ℝ) < (r : ℝ) := Nat.cast_lt.mpr (by omega)
    have hlt2 : (k : ℝ) < (r : ℝ) + 1 := by linarith
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  exact ⟨hAgg, hUpper, hLower, hDist, hSurv, hSurvPos⟩

/-! ### 3. General Half-Sample Impossibility Helper (Theorem 12 Parts 1–2) -/

lemma half_sample_impossibility_general {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ 2 * k) (hkn : k ≤ n)
    {ψ : (Fin n → ℝ) → ℝ}
    (hPos : IsPosMap ψ) (hSym : IsSymmetric ψ) (hHom : IsPosHomog ψ) (hMono : IsMonotoneOnPos ψ) :
    (k ≤ n - 1 → dualityUpper ψ < ⊤ →
      ∀ u : ℝ, 0 < u → u < 1 →
        ψ (dropVec n k u) ≤ Real.sqrt (u * (dualityUpper ψ).toReal)) ∧
    (0 < survivalFactor ψ k → dualityUpper ψ = ⊤ ∧ dualDistortion ψ = ⊤) := by
  have hPart1 : k ≤ n - 1 → dualityUpper ψ < ⊤ →
      ∀ u : ℝ, 0 < u → u < 1 →
        ψ (dropVec n k u) ≤ Real.sqrt (u * (dualityUpper ψ).toReal) := by
    intro hkn1 hFin u hu0 hu1
    set M : ℝ := u⁻¹
    have hMgt1 : 1 < M := one_lt_inv₀ hu0 |>.mpr hu1
    have hMpos : 0 < M := by linarith
    set y : Fin n → ℝ := dropVec n k M
    set v : Fin n → ℝ := dropVec n (n - k) M
    have hyPos : IsPosVec y := isPosVec_dropVec hkn hMpos
    have hvPos : IsPosVec v := isPosVec_dropVec (by omega) hMpos
    have hvLeY : ∀ i : Fin n, v i ≤ y i := by
      intro i
      unfold v y dropVec
      have h1 : n - (n - k) = k := by omega
      rw [h1]
      split_ifs with hlt1 hlt2 hlt2
      · exact le_rfl
      · exact hMgt1.le
      · omega
      · exact le_rfl
    have hvEq : v = fun i => M * (dropVec n k u ∘ Fin.revPerm) i := by
      ext i
      simp only [v, dropVec, Function.comp_apply, Fin.revPerm_apply]
      have hrev : (i.rev : ℕ) = n - 1 - (i : ℕ) := by have := Fin.val_rev i; omega
      have hilt : (i : ℕ) < n := i.isLt
      have h1 : n - (n - k) = k := by omega
      rw [h1]
      split_ifs with hlt1 hlt2 hlt2
      · omega
      · dsimp [M]; exact (inv_mul_cancel₀ hu0.ne').symm
      · rw [mul_one]
      · omega
    have hPsiV : ψ v = M * ψ (dropVec n k u) := by
      rw [hvEq, hHom M _ hMpos (isPosVec_comp_perm (isPosVec_dropVec hkn hu0) Fin.revPerm),
        hSym Fin.revPerm (dropVec n k u) (isPosVec_dropVec hkn hu0)]
    have hPsiYGe : M * ψ (dropVec n k u) ≤ ψ y := by
      rw [← hPsiV]
      exact hMono v y hvPos hyPos hvLeY
    have hInvY : invVec y = dropVec n k u := by
      ext i
      simp only [invVec, y, dropVec]
      split_ifs
      · simp
      · dsimp [M]; exact inv_inv u
    have hProdGe : M * ψ (dropVec n k u) ^ 2 ≤ ψ y * ψ (invVec y) := by
      rw [hInvY]
      have hnonneg : 0 ≤ ψ (dropVec n k u) := (hPos _ (isPosVec_dropVec hkn hu0)).le
      calc M * ψ (dropVec n k u) ^ 2
          = (M * ψ (dropVec n k u)) * ψ (dropVec n k u) := by ring
        _ ≤ ψ y * ψ (dropVec n k u) := mul_le_mul_of_nonneg_right hPsiYGe hnonneg
    have hProdLeD : ψ y * ψ (invVec y) ≤ (dualityUpper ψ).toReal := by
      have h1 := dualityUpper_ge_of_pos (ψ := ψ) hyPos
      have h2 := ENNReal.toReal_mono (ne_top_of_lt hFin) h1
      have h3 : 0 ≤ ψ y * ψ (invVec y) :=
        mul_nonneg (hPos y hyPos).le (hPos (invVec y) (isPosVec_invVec hyPos)).le
      rwa [ENNReal.toReal_ofReal h3] at h2
    have hSqLe : ψ (dropVec n k u) ^ 2 ≤ u * (dualityUpper ψ).toReal := by
      have h1 : M * ψ (dropVec n k u) ^ 2 ≤ (dualityUpper ψ).toReal := le_trans hProdGe hProdLeD
      have h2 := mul_le_mul_of_nonneg_left h1 hu0.le
      dsimp [M] at h2
      rwa [← mul_assoc, mul_inv_cancel₀ hu0.ne', one_mul] at h2
    rw [← Real.sqrt_sq (hPos _ (isPosVec_dropVec hkn hu0)).le]
    exact Real.sqrt_le_sqrt hSqLe
  refine ⟨hPart1, ?_⟩
  intro hSurvPos
  have hUpperTop : dualityUpper ψ = ⊤ := by
    by_cases hknEq : k = n
    · have hZero : survivalFactor ψ k = 0 := by
        apply survivalFactor_eq_of_tendsto_ge hkn 0
        · intro ε hε; exact (hPos _ (isPosVec_dropVec hkn hε)).le
        · intro δ hδ
          have h1Pos : 0 < ψ (onesVec n) := hPos _ (isPosVec_onesVec n)
          set ε : ℝ := δ / (2 * ψ (onesVec n))
          have hεPos : 0 < ε := by positivity
          refine ⟨ε, hεPos, ?_⟩
          have hDropEq : dropVec n k ε = fun i => ε * onesVec n i := by
            ext i; simp [dropVec, onesVec, hknEq]
          rw [hDropEq, hHom ε (onesVec n) hεPos (isPosVec_onesVec n)]
          dsimp [ε]
          have : δ / (2 * ψ (onesVec n)) * ψ (onesVec n) = δ / 2 := by
            field_simp
          linarith
      linarith
    · by_contra hne
      have hFin : dualityUpper ψ < ⊤ := lt_top_iff_ne_top.mpr hne
      set D : ℝ := (dualityUpper ψ).toReal
      have hDnonneg : 0 ≤ D := ENNReal.toReal_nonneg
      set c : ℝ := survivalFactor ψ k
      set u : ℝ := min (1 / 2) (c ^ 2 / (2 * (D + 1)))
      have huPos : 0 < u := lt_min (by norm_num) (by positivity)
      have huLt1 : u < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hBnd := hPart1 (by omega) hFin u huPos huLt1
      have hcLe : c ≤ ψ (dropVec n k u) := survivalFactor_le_of_pos hPos hkn huPos
      have hcLeSqrt : c ≤ Real.sqrt (u * D) := le_trans hcLe hBnd
      have hcSqLe : c ^ 2 ≤ u * D := by
        have h1 := pow_le_pow_left₀ hSurvPos.le hcLeSqrt 2
        rwa [Real.sq_sqrt (mul_nonneg huPos.le hDnonneg)] at h1
      have huLe : u ≤ c ^ 2 / (2 * (D + 1)) := min_le_right _ _
      have huDLt : u * D < c ^ 2 := by
        have h1 : u * D ≤ c ^ 2 / (2 * (D + 1)) * D := mul_le_mul_of_nonneg_right huLe hDnonneg
        have h2 : c ^ 2 / (2 * (D + 1)) * D < c ^ 2 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [sq_pos_of_pos hSurvPos]
        exact lt_of_le_of_lt h1 h2
      linarith
  exact ⟨hUpperTop, by simp [dualDistortion, hUpperTop]⟩

end DualityConcavityMultipleAggregators
