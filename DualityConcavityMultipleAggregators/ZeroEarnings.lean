/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DualityConcavityMultipleAggregators.ElemSymQuotients
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Zero-Earnings Analytic Continuity, Simultaneous-Zero Slopes, and Filtering Cliffs (`DualityConcavityMultipleAggregators.ZeroEarnings`)

Pure-kernel proof of Theorem 15 (`zeroEarnings_cliffs_and_centralQuotient_smooth_extension`):
1. Exact downward valuation cliffs of positive-filtered `M_{HM}^+` (`(n - 1)/n`), `M_{agg}^+`
   (`1 - P_{i₀} / ∑ P_i`), and `M_{AM}^+` (`+∞` from `0⁺` vs finite from `0⁻`).
2. Open positively homogeneous real-analytic domain `Ω_n`, exact nonnegative slice
   characterization `|{i : y_i > 0}| ≥ ⌊n/2⌋ + 1`, real-analyticity (`AnalyticOnNhd ℝ`, hence `C^∞`)
   of `Q_n^*` and `M_n^* = 1 / Q_n^*` on `Ω_n`, and strictly positive partial derivative
   `∂Q_n^*/∂y_i > 0` (`∂M_n^*/∂y_i < 0`) at every admissible nonnegative zero face (even with
   simultaneous zeros) via elementary inductive log-concavity `j e_j² ≥ (j + 1) e_{j + 1} e_{j - 1}`.
3. Domain caveats: `n = 2` vanishing, `n = 4` signed non-monotonicity witness `(4, -1, -1, 0) ∈ Ω_4`
   with `∂(e_3/e_1)/∂y_4 = -9/2 < 0`, and exact `n = 3` threshold `y_3 > -(y_1 ∥ y_2)`.
-/

@[expose] public section

namespace DualityConcavityMultipleAggregators

open scoped Topology ContDiff

/-! ### 1. Elementary Inductive Newton / Log-Concavity Inequality for `elemSym` -/

lemma elemSym_pos_iff_card_posIdx_ge {n k : ℕ} {y : Fin n → ℝ} (hy : IsNonnegVec y) :
    0 < elemSym k y ↔ k ≤ (posIdx y).card := by
  constructor
  · intro hpos
    by_contra hlt
    push Not at hlt
    have h0 : elemSym k y = 0 := by
      unfold elemSym
      refine Finset.sum_eq_zero fun S hS => ?_
      have hCardS : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hNotSub : ¬ S ⊆ posIdx y := fun hSub => by
        have := Finset.card_le_card hSub; omega
      rw [Finset.not_subset] at hNotSub
      obtain ⟨i₀, hi₀S, hi₀NotP⟩ := hNotSub
      have hy0 : y i₀ = 0 := by
        have hle : y i₀ ≤ 0 := not_lt.mp fun hp =>
          hi₀NotP (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hp⟩)
        exact le_antisymm hle (hy i₀)
      exact Finset.prod_eq_zero hi₀S hy0
    linarith
  · intro hle
    obtain ⟨S, hSub, hCard⟩ := Finset.exists_subset_card_eq hle
    have hMem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hCard⟩
    have hProdPos : 0 < ∏ i ∈ S, y i :=
      Finset.prod_pos fun i hi => (Finset.mem_filter.mp (hSub hi)).2
    unfold elemSym
    exact Finset.sum_pos' (fun T _ => Finset.prod_nonneg fun i _ => hy i) ⟨S, hMem, hProdPos⟩

lemma elemSym_eq_zero_of_le_eq_zero {n k l : ℕ} {y : Fin n → ℝ} (hy : IsNonnegVec y)
    (hkl : k ≤ l) (h0 : elemSym k y = 0) : elemSym l y = 0 := by
  by_contra hne
  have hpos : 0 < elemSym l y := lt_of_le_of_ne (elemSym_nonneg l hy) (Ne.symm hne)
  have hcard : l ≤ (posIdx y).card := (elemSym_pos_iff_card_posIdx_ge hy).mp hpos
  have hkpos : 0 < elemSym k y := (elemSym_pos_iff_card_posIdx_ge hy).mpr (le_trans hkl hcard)
  linarith

lemma elemSym_one_sq_ge_two_elemSym_two {n : ℕ} (y : Fin n → ℝ) :
    2 * elemSym 2 y ≤ elemSym 1 y ^ 2 := by
  induction n with
  | zero =>
    rw [elemSym_of_gt (by omega : 0 < 2), elemSym_of_gt (by omega : 0 < 1)]
    norm_num
  | succ m ih =>
    have h1 := elemSym_split_coord 0 y 0
    have h2 := elemSym_split_coord 1 y 0
    rw [elemSym_zero] at h1
    have hIH := ih (deleteCoord y 0)
    rw [h1, h2]
    nlinarith [sq_nonneg (y 0), sq_nonneg (elemSym 1 (deleteCoord y 0))]

/-- Elementary inductive log-concavity (`j * e_j² ≥ (j + 1) * e_{j + 1} * e_{j - 1}`) on `ℝ_{≥0}^m`. -/
lemma elemSym_newton_logconcave :
    ∀ (m : ℕ) (y : Fin m → ℝ), IsNonnegVec y →
      ∀ j : ℕ, 1 ≤ j →
        ((j : ℝ) + 1) * (elemSym (j + 1) y * elemSym (j - 1) y) ≤ (j : ℝ) * elemSym j y ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro y _ j hj
    have h0 : elemSym (j + 1) y = 0 := elemSym_of_gt (by omega) y
    rw [h0, zero_mul, mul_zero]
    positivity
  | succ m ih =>
    intro y hy j hj
    set y' : Fin m → ℝ := deleteCoord y 0
    have hy' : IsNonnegVec y' := fun i => hy ((0 : Fin (m + 1)).succAbove i)
    set x : ℝ := y 0
    have hx : 0 ≤ x := hy 0
    cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero =>
        -- j = 1: 2 * e_2 * e_0 ≤ 1 * e_1²
        have h := elemSym_one_sq_ge_two_elemSym_two y
        rw [elemSym_zero, mul_one]
        norm_num
        linarith
      | succ k =>
        -- j = k + 2 ≥ 2
        set j := k + 2
        have hj1 : 1 ≤ j - 1 := by omega
        have hSplit1 : elemSym (j + 1) y = elemSym (j + 1) y' + x * elemSym j y' :=
          elemSym_split_coord j y 0
        have hSplit0 : elemSym j y = elemSym j y' + x * elemSym (j - 1) y' := by
          have : j = (j - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [elemSym_split_coord (j - 1) y 0, ← this]
        have hSplitM : elemSym (j - 1) y = elemSym (j - 1) y' + x * elemSym (j - 2) y' := by
          have : j - 1 = (j - 2) + 1 := by omega
          conv_lhs => rw [this]
          rw [elemSym_split_coord (j - 2) y 0, ← this]
        have hIHj := ih y' hy' j (by omega)
        have hIHjm1 := ih y' hy' (j - 1) hj1
        have hSub1 : j - 1 + 1 = j := by omega
        have hSub2 : j - 1 - 1 = j - 2 := by omega
        rw [hSub1, hSub2] at hIHjm1
        have hCastJ : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
        rw [hCastJ] at hIHjm1
        have hE0 : 0 ≤ elemSym j y' := elemSym_nonneg j hy'
        have hE1 : 0 ≤ elemSym (j + 1) y' := elemSym_nonneg (j + 1) hy'
        have hEm1 : 0 ≤ elemSym (j - 1) y' := elemSym_nonneg (j - 1) hy'
        have hEm2 : 0 ≤ elemSym (j - 2) y' := elemSym_nonneg (j - 2) hy'
        have hjPos : (0 : ℝ) < (j : ℝ) := by positivity
        have hjm1Pos : (0 : ℝ) < (j : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ j)
          linarith
        -- Coefficient 1 (x^0): j * E_j^2 - (j+1) * E_{j+1} * E_{j-1} ≥ 0
        have hC0 : 0 ≤ (j : ℝ) * elemSym j y' ^ 2 -
            ((j : ℝ) + 1) * (elemSym (j + 1) y' * elemSym (j - 1) y') := by linarith
        -- Coefficient 2 (x^2): j * E_{j-1}^2 - (j+1) * E_j * E_{j-2} ≥ 0
        have hC2 : 0 ≤ (j : ℝ) * elemSym (j - 1) y' ^ 2 -
            ((j : ℝ) + 1) * (elemSym j y' * elemSym (j - 2) y') := by
          have hMul : ((j : ℝ) - 1) * ((j : ℝ) * elemSym (j - 1) y' ^ 2 -
              ((j : ℝ) + 1) * (elemSym j y' * elemSym (j - 2) y')) =
              (j : ℝ) * (((j : ℝ) - 1) * elemSym (j - 1) y' ^ 2 -
                (j : ℝ) * (elemSym j y' * elemSym (j - 2) y')) +
              elemSym j y' * elemSym (j - 2) y' := by ring
          have hPosMul : 0 ≤ ((j : ℝ) - 1) * ((j : ℝ) * elemSym (j - 1) y' ^ 2 -
              ((j : ℝ) + 1) * (elemSym j y' * elemSym (j - 2) y')) := by
            rw [hMul]
            have h1 : 0 ≤ ((j : ℝ) - 1) * elemSym (j - 1) y' ^ 2 -
                (j : ℝ) * (elemSym j y' * elemSym (j - 2) y') := by linarith
            nlinarith [mul_nonneg hE0 hEm2]
          nlinarith
        -- Coefficient 3 (x^1): (j - 1) * E_j * E_{j-1} - (j + 1) * E_{j+1} * E_{j-2} ≥ 0
        have hC1 : 0 ≤ ((j : ℝ) - 1) * (elemSym j y' * elemSym (j - 1) y') -
            ((j : ℝ) + 1) * (elemSym (j + 1) y' * elemSym (j - 2) y') := by
          by_cases hEz : elemSym j y' = 0 ∨ elemSym (j - 1) y' = 0
          · rcases hEz with hEj0 | hEjm10
            · have hEp0 := elemSym_eq_zero_of_le_eq_zero hy' (by omega : j ≤ j + 1) hEj0
              rw [hEj0, hEp0]; ring_nf; exact le_rfl
            · have hEp0 := elemSym_eq_zero_of_le_eq_zero hy' (by omega : j - 1 ≤ j + 1) hEjm10
              rw [hEjm10, hEp0]; ring_nf; exact le_rfl
          · push Not at hEz
            have hEjPos : 0 < elemSym j y' := lt_of_le_of_ne hE0 (Ne.symm hEz.1)
            have hEjm1Pos : 0 < elemSym (j - 1) y' := lt_of_le_of_ne hEm1 (Ne.symm hEz.2)
            have h1 : ((j : ℝ) + 1) * (elemSym (j + 1) y' * elemSym (j - 1) y') ≤
                (j : ℝ) * elemSym j y' ^ 2 := hIHj
            have h2 : (j : ℝ) * (elemSym j y' * elemSym (j - 2) y') ≤
                ((j : ℝ) - 1) * elemSym (j - 1) y' ^ 2 := by linarith
            have hProd := mul_le_mul h1 h2 (by positivity) (by positivity)
            have hFactor : 0 < (j : ℝ) * elemSym j y' * elemSym (j - 1) y' := by positivity
            have hRe : ((j : ℝ) * elemSym j y' * elemSym (j - 1) y') *
                (((j : ℝ) + 1) * (elemSym (j + 1) y' * elemSym (j - 2) y')) ≤
                ((j : ℝ) * elemSym j y' * elemSym (j - 1) y') *
                (((j : ℝ) - 1) * (elemSym j y' * elemSym (j - 1) y')) := by
              nlinarith
            nlinarith
        -- Combine all three nonnegative coefficients
        rw [hSplit1, hSplit0, hSplitM]
        have hExp : (j : ℝ) * (elemSym j y' + x * elemSym (j - 1) y') ^ 2 -
            ((j : ℝ) + 1) * ((elemSym (j + 1) y' + x * elemSym j y') *
              (elemSym (j - 1) y' + x * elemSym (j - 2) y')) =
            ((j : ℝ) * elemSym j y' ^ 2 - ((j : ℝ) + 1) * (elemSym (j + 1) y' * elemSym (j - 1) y')) +
            x * (((j : ℝ) - 1) * (elemSym j y' * elemSym (j - 1) y') -
              ((j : ℝ) + 1) * (elemSym (j + 1) y' * elemSym (j - 2) y')) +
            x ^ 2 * ((j : ℝ) * elemSym (j - 1) y' ^ 2 -
              ((j : ℝ) + 1) * (elemSym j y' * elemSym (j - 2) y')) := by ring
        nlinarith [sq_nonneg x]

/-! ### 2. Smoothness / Real-Analyticity (`C^ω`) and Coordinate Derivatives of `elemSym` -/

lemma elemSym_contDiff_omega {n : ℕ} (k : ℕ) :
    ContDiff ℝ ω (elemSym (n := n) k) := by
  unfold elemSym
  refine ContDiff.sum fun S _ => ?_
  have hProd : ∀ T : Finset (Fin n), ContDiff ℝ ω (fun y : Fin n → ℝ => ∏ i ∈ T, y i) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert a s ha ih =>
      have hEq : (fun y : Fin n → ℝ => ∏ i ∈ insert a s, y i) =
          fun y => y a * ∏ i ∈ s, y i := funext fun y => Finset.prod_insert ha
      rw [hEq]
      exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) a).mul ih
  exact hProd S

lemma elemSym_update_linear {m : ℕ} (k : ℕ) (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (t : ℝ) :
    elemSym (k + 1) (Function.update y i t) =
      elemSym (k + 1) (deleteCoord y i) + t * elemSym k (deleteCoord y i) := by
  rw [elemSym_split_coord k (Function.update y i t) i, Function.update_self]
  have hDel : deleteCoord (Function.update y i t) i = deleteCoord y i := by
    ext j
    simp [deleteCoord]
  rw [hDel]

lemma hasDerivAt_elemSym_update {m : ℕ} (k : ℕ) (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    HasDerivAt (fun t : ℝ => elemSym (k + 1) (Function.update y i t))
      (elemSym k (deleteCoord y i)) 0 := by
  have hFn : (fun t : ℝ => elemSym (k + 1) (Function.update y i t)) =
      fun t : ℝ => elemSym (k + 1) (deleteCoord y i) + t * elemSym k (deleteCoord y i) :=
    funext (elemSym_update_linear k y i)
  rw [hFn, hasDerivAt_const_add_iff]
  simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (elemSym k (deleteCoord y i))

lemma hasDerivAt_elemSym_zero_update {m : ℕ} (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    HasDerivAt (fun t : ℝ => elemSym 0 (Function.update y i t)) 0 0 := by
  have hFn : (fun t : ℝ => elemSym 0 (Function.update y i t)) = fun _ => 1 :=
    funext fun _ => elemSym_zero _
  rw [hFn]
  exact hasDerivAt_const 0 1

lemma deleteCoord_card_posIdx_of_zero {m : ℕ} {y : Fin (m + 1) → ℝ} {i : Fin (m + 1)}
    (hy0 : y i = 0) :
    (posIdx (deleteCoord y i)).card = (posIdx y).card := by
  refine Finset.card_bij (fun j _ => i.succAbove j) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ h
    exact Fin.succAbove_right_injective h
  · intro k hk
    have hkPos : 0 < y k := (Finset.mem_filter.mp hk).2
    have hne : k ≠ i := fun h => by rw [h, hy0] at hkPos; exact lt_irrefl 0 hkPos
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkPos⟩, rfl⟩

/-! ### 3. Theorem 15: Positive-Filtered Valuation Cliffs, Smooth Extension, and Simultaneous-Zero Slopes -/

/-- Theorem 15 (`zeroEarnings_cliffs_and_centralQuotient_smooth_extension`, Zero-Earnings Analytic
Continuity and Simultaneous-Zero Positive Slope of `Q_n^*` vs. Positive-Filtered Valuation Cliffs). -/
theorem zeroEarnings_cliffs_and_centralQuotient_smooth_extension :
    (∀ (n : ℕ), 2 ≤ n → ∀ (P E : Fin n → ℝ) (i₀ : Fin n),
      (∀ i, 0 < P i) → (∀ i, i ≠ i₀ → 0 < E i) →
      let E_eps : ℝ → Fin n → ℝ := fun ε => Function.update E i₀ ε
      let y_eps : ℝ → Fin n → ℝ := fun ε i => E_eps ε i / P i
      let limPlusHM : ℝ := (n : ℝ) / ∑ i ∈ Finset.univ.erase i₀, E i / P i
      let limMinusHM : ℝ := ((n : ℝ) - 1) / ∑ i ∈ Finset.univ.erase i₀, E i / P i
      let limPlusAgg : ℝ := (∑ i, P i) / ∑ i ∈ Finset.univ.erase i₀, E i
      let limMinusAgg : ℝ := (∑ i ∈ Finset.univ.erase i₀, P i) / ∑ i ∈ Finset.univ.erase i₀, E i
      let limMinusAM : ℝ := (∑ i ∈ Finset.univ.erase i₀, P i / E i) / ((n : ℝ) - 1)
      Filter.Tendsto (fun ε => filteredHM (y_eps ε)) (𝓝[>] 0) (𝓝 limPlusHM) ∧
      Filter.Tendsto (fun ε => filteredHM (y_eps ε)) (𝓝[<] 0) (𝓝 limMinusHM) ∧
      limMinusHM / limPlusHM = ((n : ℝ) - 1) / (n : ℝ) ∧
      Filter.Tendsto (fun ε => filteredAgg P (E_eps ε)) (𝓝[>] 0) (𝓝 limPlusAgg) ∧
      Filter.Tendsto (fun ε => filteredAgg P (E_eps ε)) (𝓝[<] 0) (𝓝 limMinusAgg) ∧
      limMinusAgg / limPlusAgg = 1 - P i₀ / ∑ i, P i ∧
      (1 - P i₀ / ∑ i, P i = ((n : ℝ) - 1) / (n : ℝ) ↔
        P i₀ = (∑ i ∈ Finset.univ.erase i₀, P i) / ((n : ℝ) - 1)) ∧
      (∀ ε : ℝ, 0 < ε →
        filteredAM P (E_eps ε) =
          P i₀ / ((n : ℝ) * ε) + (∑ i ∈ Finset.univ.erase i₀, P i / E i) / (n : ℝ)) ∧
      Filter.Tendsto (fun ε => filteredAM P (E_eps ε)) (𝓝[>] 0) Filter.atTop ∧
      Filter.Tendsto (fun ε => filteredAM P (E_eps ε)) (𝓝[<] 0) (𝓝 limMinusAM)) ∧
    (∀ (n : ℕ), 3 ≤ n →
      IsOpen (centralQuotientDomain n) ∧
      (∀ (c : ℝ) (y : Fin n → ℝ), 0 < c → y ∈ centralQuotientDomain n →
        (fun i => c * y i) ∈ centralQuotientDomain n) ∧
      (∀ y : Fin n → ℝ, IsNonnegVec y →
        (y ∈ centralQuotientDomain n ↔ n / 2 + 1 ≤ (posIdx y).card)) ∧
      (∀ y ∈ centralQuotientDomain n,
        0 < centralElemSymQuot n y ∧ 0 < (centralElemSymQuot n y)⁻¹) ∧
      AnalyticOnNhd ℝ (centralElemSymQuot n) (centralQuotientDomain n) ∧
      AnalyticOnNhd ℝ (fun y : Fin n → ℝ => (centralElemSymQuot n y)⁻¹) (centralQuotientDomain n) ∧
      (∀ y ∈ centralQuotientDomain n, IsNonnegVec y → ∀ i : Fin n, y i = 0 →
        ∃ dQ dM : ℝ, 0 < dQ ∧ dM < 0 ∧
          HasDerivAt (fun t : ℝ => centralElemSymQuot n (Function.update y i t)) dQ 0 ∧
          HasDerivAt (fun t : ℝ => (centralElemSymQuot n (Function.update y i t))⁻¹) dM 0)) ∧
    (∀ y₁ : ℝ, 0 < y₁ → centralElemSymQuot 2 (![y₁, 0] : Fin 2 → ℝ) = 0) ∧
    (let yBad : Fin 4 → ℝ := ![4, -1, -1, 0];
      yBad ∈ centralQuotientDomain 4 ∧
      HasDerivAt
        (fun t : ℝ => elemSym 3 (Function.update yBad 3 t) / elemSym 1 (Function.update yBad 3 t))
        (-9 / 2 : ℝ) 0 ∧
      HasDerivAt
        (fun t : ℝ => centralElemSymQuot 4 (Function.update yBad 3 t))
        (-9 / (4 * Real.sqrt 2)) 0) ∧
    (∀ y₁ y₂ y₃ : ℝ, 0 < y₁ → 0 < y₂ →
      ((![y₁, y₂, y₃] : Fin 3 → ℝ) ∈ centralQuotientDomain 3 ↔ -(parallelSum y₁ y₂) < y₃)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Positive-filtered valuation cliffs
    intro n hn P E i₀ hP hE
    dsimp only
    set E_eps : ℝ → Fin n → ℝ := fun ε => Function.update E i₀ ε
    set y_eps : ℝ → Fin n → ℝ := fun ε i => E_eps ε i / P i
    set Sy : ℝ := ∑ i ∈ Finset.univ.erase i₀, E i / P i
    set SE : ℝ := ∑ i ∈ Finset.univ.erase i₀, E i
    set SP : ℝ := ∑ i ∈ Finset.univ.erase i₀, P i
    set SAM : ℝ := ∑ i ∈ Finset.univ.erase i₀, P i / E i
    have hEraseCard : (Finset.univ.erase i₀).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hEraseNe : (Finset.univ.erase i₀).Nonempty := Finset.card_pos.mp (by omega)
    have hSyPos : 0 < Sy := Finset.sum_pos (fun i hi =>
      div_pos (hE i (Finset.mem_erase.mp hi).1) (hP i)) hEraseNe
    have hSEPos : 0 < SE := Finset.sum_pos (fun i hi =>
      hE i (Finset.mem_erase.mp hi).1) hEraseNe
    have hSPPos : 0 < SP := Finset.sum_pos (fun i _ => hP i) hEraseNe
    have hPsumEq : ∑ i : Fin n, P i = P i₀ + SP :=
      (Finset.add_sum_erase Finset.univ P (Finset.mem_univ i₀)).symm
    have hPsumPos : 0 < ∑ i : Fin n, P i := by linarith [hP i₀]
    have hPosIdx_gt : ∀ ε : ℝ, 0 < ε → posIdx (E_eps ε) = Finset.univ ∧ posIdx (y_eps ε) = Finset.univ := by
      intro ε hε
      constructor
      · ext i; simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, E_eps]
        by_cases hi : i = i₀
        · subst hi; simpa using hε
        · simpa [Function.update_of_ne hi] using hE i hi
      · ext i; simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, y_eps, E_eps]
        by_cases hi : i = i₀
        · subst hi; simpa using div_pos hε (hP i)
        · simpa [Function.update_of_ne hi] using div_pos (hE i hi) (hP i)
    have hPosIdx_lt : ∀ ε : ℝ, ε < 0 →
        posIdx (E_eps ε) = Finset.univ.erase i₀ ∧ posIdx (y_eps ε) = Finset.univ.erase i₀ := by
      intro ε hε
      constructor
      · ext i; simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true, E_eps]
        by_cases hi : i = i₀
        · subst hi; simp [not_lt.mpr hε.le]
        · simp [hi, hE i hi]
      · ext i; simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true, y_eps, E_eps]
        by_cases hi : i = i₀
        · subst hi
          have hle : ε / P i ≤ 0 := div_nonpos_of_nonpos_of_nonneg hε.le (hP i).le
          simp [not_lt.mpr hle]
        · simp [hi, div_pos (hE i hi) (hP i)]
    have hHM_pos : ∀ ε : ℝ, 0 < ε → filteredHM (y_eps ε) = (n : ℝ) / (ε / P i₀ + Sy) := by
      intro ε hε
      unfold filteredHM
      rw [(hPosIdx_gt ε hε).2, Finset.card_univ, Fintype.card_fin,
        ← Finset.add_sum_erase Finset.univ (y_eps ε) (Finset.mem_univ i₀)]
      have hRest : ∑ i ∈ Finset.univ.erase i₀, y_eps ε i = Sy :=
        Finset.sum_congr rfl fun i hi => by simp [y_eps, E_eps, Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hRest]; simp [y_eps, E_eps]
    have hHM_neg : ∀ ε : ℝ, ε < 0 → filteredHM (y_eps ε) = ((n : ℝ) - 1) / Sy := by
      intro ε hε
      unfold filteredHM
      rw [(hPosIdx_lt ε hε).2, hEraseCard, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by
        simp [y_eps, E_eps, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    have hAgg_pos : ∀ ε : ℝ, 0 < ε → filteredAgg P (E_eps ε) = (∑ i, P i) / (ε + SE) := by
      intro ε hε
      unfold filteredAgg
      rw [(hPosIdx_gt ε hε).1, ← Finset.add_sum_erase Finset.univ (E_eps ε) (Finset.mem_univ i₀)]
      have hRest : ∑ i ∈ Finset.univ.erase i₀, E_eps ε i = SE :=
        Finset.sum_congr rfl fun i hi => by simp [E_eps, Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hRest]; simp [E_eps]
    have hAgg_neg : ∀ ε : ℝ, ε < 0 → filteredAgg P (E_eps ε) = SP / SE := by
      intro ε hε
      unfold filteredAgg
      rw [(hPosIdx_lt ε hε).1]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by
        simp [E_eps, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    have hAM_pos : ∀ ε : ℝ, 0 < ε →
        filteredAM P (E_eps ε) = P i₀ / ((n : ℝ) * ε) + SAM / (n : ℝ) := by
      intro ε hε
      unfold filteredAM
      rw [(hPosIdx_gt ε hε).1, Finset.card_univ, Fintype.card_fin,
        ← Finset.add_sum_erase Finset.univ (fun i => P i / E_eps ε i) (Finset.mem_univ i₀)]
      have hRest : ∑ i ∈ Finset.univ.erase i₀, P i / E_eps ε i = SAM :=
        Finset.sum_congr rfl fun i hi => by simp [E_eps, Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hRest]
      simp only [E_eps, Function.update_self]
      have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hAM_neg : ∀ ε : ℝ, ε < 0 → filteredAM P (E_eps ε) = SAM / ((n : ℝ) - 1) := by
      intro ε hε
      unfold filteredAM
      rw [(hPosIdx_lt ε hε).1, hEraseCard, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by
        simp [E_eps, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hAM_pos, ?_, ?_⟩
    · -- Tendsto filteredHM on 𝓝[>] 0
      have hCont : Filter.Tendsto (fun ε : ℝ => (n : ℝ) / (ε / P i₀ + Sy)) (𝓝[>] 0) (𝓝 ((n : ℝ) / Sy)) := by
        have hDen : Filter.Tendsto (fun ε : ℝ => ε / P i₀ + Sy) (𝓝[>] 0) (𝓝 (0 / P i₀ + Sy)) :=
          (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.div_const (P i₀) |>.continuousAt)).add
            tendsto_const_nhds
        rw [zero_div, zero_add] at hDen
        exact tendsto_const_nhds.div hDen hSyPos.ne'
      refine hCont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hHM_pos ε hε).symm
    · -- Tendsto filteredHM on 𝓝[<] 0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hHM_neg ε hε).symm
    · -- HM cliff ratio
      have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hSyPos.ne', hnNe]
    · -- Tendsto filteredAgg on 𝓝[>] 0
      have hCont : Filter.Tendsto (fun ε : ℝ => (∑ i, P i) / (ε + SE)) (𝓝[>] 0) (𝓝 ((∑ i, P i) / SE)) := by
        have hDen : Filter.Tendsto (fun ε : ℝ => ε + SE) (𝓝[>] 0) (𝓝 (0 + SE)) :=
          (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).add tendsto_const_nhds
        rw [zero_add] at hDen
        exact tendsto_const_nhds.div hDen hSEPos.ne'
      refine hCont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hAgg_pos ε hε).symm
    · -- Tendsto filteredAgg on 𝓝[<] 0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hAgg_neg ε hε).symm
    · -- Agg cliff ratio
      rw [hPsumEq]
      have hSumNe : P i₀ + SP ≠ 0 := by linarith [hP i₀]
      field_simp [hSEPos.ne', hSumNe]
      ring
    · -- Agg = HM cliff iff condition
      rw [hPsumEq]
      have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1Ne : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hSumNe : P i₀ + SP ≠ 0 := by linarith [hP i₀]
      constructor <;> intro h
      · field_simp [hnNe, hn1Ne, hSumNe] at h ⊢; linarith
      · field_simp [hnNe, hn1Ne, hSumNe] at h ⊢; linarith
    · -- Tendsto filteredAM on 𝓝[>] 0 to atTop
      have hInv : Filter.Tendsto (fun ε : ℝ => P i₀ / (n : ℝ) * ε⁻¹ + SAM / (n : ℝ))
          (𝓝[>] 0) Filter.atTop := by
        have hPosC : 0 < P i₀ / (n : ℝ) := div_pos (hP i₀) (Nat.cast_pos.mpr (by omega))
        exact (Filter.Tendsto.const_mul_atTop hPosC tendsto_inv_nhdsGT_zero).atTop_add tendsto_const_nhds
      refine hInv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hAM_pos ε hε]
      ring
    · -- Tendsto filteredAM on 𝓝[<] 0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hAM_neg ε hε).symm
  · -- Part 2: Ω_n, real-analyticity, and simultaneous-zero positive slope for all n ≥ 3
    intro n hn
    have hOpen : IsOpen (centralQuotientDomain n) := by
      unfold centralQuotientDomain
      split_ifs
      · exact (isOpen_lt continuous_const (elemSym_contDiff_omega (n / 2)).continuous).inter
          (isOpen_lt continuous_const (elemSym_contDiff_omega (n / 2 + 1)).continuous)
      · exact (isOpen_lt continuous_const (elemSym_contDiff_omega (n / 2 - 1)).continuous).inter
          (isOpen_lt continuous_const (elemSym_contDiff_omega (n / 2 + 1)).continuous)
    have hHomDom : ∀ (c : ℝ) (y : Fin n → ℝ), 0 < c → y ∈ centralQuotientDomain n →
        (fun i => c * y i) ∈ centralQuotientDomain n := by
      intro c y hc hy
      unfold centralQuotientDomain at hy ⊢
      split_ifs at hy ⊢
      · exact ⟨by rw [elemSym_const_mul]; exact mul_pos (pow_pos hc _) hy.1,
          by rw [elemSym_const_mul]; exact mul_pos (pow_pos hc _) hy.2⟩
      · exact ⟨by rw [elemSym_const_mul]; exact mul_pos (pow_pos hc _) hy.1,
          by rw [elemSym_const_mul]; exact mul_pos (pow_pos hc _) hy.2⟩
    have hNonnegSlice : ∀ y : Fin n → ℝ, IsNonnegVec y →
        (y ∈ centralQuotientDomain n ↔ n / 2 + 1 ≤ (posIdx y).card) := by
      intro y hy
      unfold centralQuotientDomain
      split_ifs
      · simp only [Set.mem_ofPred_eq, elemSym_pos_iff_card_posIdx_ge hy]
        omega
      · simp only [Set.mem_ofPred_eq, elemSym_pos_iff_card_posIdx_ge hy]
        omega
    have hPosOn : ∀ y ∈ centralQuotientDomain n,
        0 < centralElemSymQuot n y ∧ 0 < (centralElemSymQuot n y)⁻¹ := by
      intro y hy
      have hQpos : 0 < centralElemSymQuot n y := by
        unfold centralElemSymQuot
        unfold centralQuotientDomain at hy
        split_ifs at hy ⊢
        · exact div_pos hy.2 hy.1
        · exact Real.sqrt_pos.mpr (div_pos hy.2 hy.1)
      exact ⟨hQpos, inv_pos.mpr hQpos⟩
    have hContDiffQ : ContDiffOn ℝ ω (centralElemSymQuot n) (centralQuotientDomain n) := by
      unfold centralElemSymQuot
      split_ifs with hodd
      · refine (elemSym_contDiff_omega (n / 2 + 1)).contDiffOn.div
          (elemSym_contDiff_omega (n / 2)).contDiffOn fun y hy => ?_
        unfold centralQuotientDomain at hy
        simp only [hodd, ↓reduceIte, Set.mem_ofPred_eq] at hy
        exact hy.1.ne'
      · refine ((elemSym_contDiff_omega (n / 2 + 1)).contDiffOn.div
          (elemSym_contDiff_omega (n / 2 - 1)).contDiffOn fun y hy => ?_).sqrt fun y hy => ?_
        · unfold centralQuotientDomain at hy
          simp only [hodd, ↓reduceIte, Set.mem_ofPred_eq] at hy
          exact hy.1.ne'
        · unfold centralQuotientDomain at hy
          simp only [hodd, ↓reduceIte, Set.mem_ofPred_eq] at hy
          exact (div_pos hy.2 hy.1).ne'
    have hContDiffM : ContDiffOn ℝ ω (fun y : Fin n → ℝ => (centralElemSymQuot n y)⁻¹)
        (centralQuotientDomain n) :=
      hContDiffQ.inv fun y hy => (hPosOn y hy).1.ne'
    have hAnalyticQ : AnalyticOnNhd ℝ (centralElemSymQuot n) (centralQuotientDomain n) :=
      fun y hy => (hContDiffQ.contDiffAt (hOpen.mem_nhds hy)).analyticAt
    have hAnalyticM : AnalyticOnNhd ℝ (fun y : Fin n → ℝ => (centralElemSymQuot n y)⁻¹)
        (centralQuotientDomain n) :=
      fun y hy => (hContDiffM.contDiffAt (hOpen.mem_nhds hy)).analyticAt
    have hSlope : ∀ y ∈ centralQuotientDomain n, IsNonnegVec y → ∀ i : Fin n, y i = 0 →
        ∃ dQ dM : ℝ, 0 < dQ ∧ dM < 0 ∧
          HasDerivAt (fun t : ℝ => centralElemSymQuot n (Function.update y i t)) dQ 0 ∧
          HasDerivAt (fun t : ℝ => (centralElemSymQuot n (Function.update y i t))⁻¹) dM 0 := by
      intro y hy hNonneg i hy0
      cases n with
      | zero => omega
      | succ m =>
        set y' : Fin m → ℝ := deleteCoord y i
        have hy'Nonneg : IsNonnegVec y' := fun j => hNonneg (i.succAbove j)
        have hCardP : (m + 1) / 2 + 1 ≤ (posIdx y').card := by
          rw [deleteCoord_card_posIdx_of_zero hy0]
          exact (hNonnegSlice y hNonneg).mp hy
        have hUpdate0 : Function.update y i 0 = y := by
          ext j; by_cases hj : j = i
          · subst hj; simp [hy0]
          · simp [Function.update_of_ne hj]
        have hQpos : 0 < centralElemSymQuot (m + 1) y := (hPosOn y hy).1
        -- Split by parity of m + 1
        by_cases hodd : (m + 1) % 2 = 1
        · set r : ℕ := (m + 1) / 2
          have hr1 : 1 ≤ r := by omega
          have hErPos : 0 < elemSym r y' :=
            (elemSym_pos_iff_card_posIdx_ge hy'Nonneg).mpr (by omega)
          have hNewt := elemSym_newton_logconcave m y' hy'Nonneg r hr1
          -- r * E_r^2 ≥ (r + 1) * E_{r+1} * E_{r-1} ⇒ E_r^2 - E_{r+1} * E_{r-1} > 0
          have hNumPos : 0 < elemSym r y' * elemSym r y' -
              elemSym (r + 1) y' * elemSym (r - 1) y' := by
            have hr1Pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
            nlinarith [sq_pos_of_pos hErPos]
          have hDnum : HasDerivAt (fun t : ℝ => elemSym (r + 1) (Function.update y i t))
              (elemSym r y') 0 := hasDerivAt_elemSym_update r y i
          have hDden : HasDerivAt (fun t : ℝ => elemSym r (Function.update y i t))
              (elemSym (r - 1) y') 0 := by
            have hEq : r = (r - 1) + 1 := by omega
            simpa [← hEq] using hasDerivAt_elemSym_update (r - 1) y i
          have hValNum : elemSym (r + 1) (Function.update y i 0) = elemSym (r + 1) y' := by
            rw [elemSym_update_linear]; simp [y']
          have hValDen : elemSym r (Function.update y i 0) = elemSym r y' := by
            have hEq : r = (r - 1) + 1 := by omega
            conv_lhs => rw [hEq]
            rw [elemSym_update_linear, ← hEq]; simp [y']
          have hDdiv0 := hDnum.div hDden (by rw [hValDen]; exact hErPos.ne')
          rw [hValNum, hValDen] at hDdiv0
          have hDdiv : HasDerivAt (fun t : ℝ => centralElemSymQuot (m + 1) (Function.update y i t))
              ((elemSym r y' * elemSym r y' - elemSym (r + 1) y' * elemSym (r - 1) y') /
                elemSym r y' ^ 2) 0 :=
            hDdiv0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
              unfold centralElemSymQuot; simp [hodd, r])
          set dQ : ℝ := (elemSym r y' * elemSym r y' - elemSym (r + 1) y' * elemSym (r - 1) y') /
            elemSym r y' ^ 2
          have hdQPos : 0 < dQ := div_pos hNumPos (sq_pos_of_pos hErPos)
          have hDinv := hDdiv.inv (by rw [hUpdate0]; exact hQpos.ne')
          rw [hUpdate0] at hDinv
          refine ⟨dQ, -dQ / centralElemSymQuot (m + 1) y ^ 2, hdQPos, ?_, hDdiv, hDinv⟩
          exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hdQPos) (sq_pos_of_pos hQpos)
        · set r : ℕ := (m + 1) / 2
          have hr2 : 2 ≤ r := by omega
          have hErPos : 0 < elemSym r y' :=
            (elemSym_pos_iff_card_posIdx_ge hy'Nonneg).mpr (by omega)
          have hErm1Pos : 0 < elemSym (r - 1) y' :=
            (elemSym_pos_iff_card_posIdx_ge hy'Nonneg).mpr (by omega)
          have hErp1Pos : 0 < elemSym (r + 1) y' :=
            (elemSym_pos_iff_card_posIdx_ge hy'Nonneg).mpr (by omega)
          have hN1 := elemSym_newton_logconcave m y' hy'Nonneg r (by omega)
          have hN2 := elemSym_newton_logconcave m y' hy'Nonneg (r - 1) (by omega)
          have hSub1 : r - 1 + 1 = r := by omega
          have hSub2 : r - 1 - 1 = r - 2 := by omega
          rw [hSub1, hSub2, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hN2
          -- Multiply hN1 and hN2 to get (r - 1) * E_r * E_{r-1} ≥ (r + 1) * E_{r+1} * E_{r-2}
          have hNumPos : 0 < elemSym r y' * elemSym (r - 1) y' -
              elemSym (r + 1) y' * elemSym (r - 2) y' := by
            have hE2nn : 0 ≤ elemSym (r - 2) y' := elemSym_nonneg (r - 2) hy'Nonneg
            have hrGe2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
            have hN2nn : 0 ≤ ((r : ℝ) - 1 + 1) * (elemSym r y' * elemSym (r - 2) y') :=
              mul_nonneg (by linarith) (mul_nonneg hErPos.le hE2nn)
            have hN1rhs : 0 ≤ (r : ℝ) * elemSym r y' ^ 2 := by positivity
            have hProd := mul_le_mul hN1 hN2 hN2nn hN1rhs
            have hFacPos : 0 < (r : ℝ) * elemSym r y' * elemSym (r - 1) y' := by positivity
            have hCmp : ((r : ℝ) + 1) * (elemSym (r + 1) y' * elemSym (r - 2) y') ≤
                ((r : ℝ) - 1) * (elemSym r y' * elemSym (r - 1) y') := by
              nlinarith
            nlinarith [mul_pos hErPos hErm1Pos]
          have hDnum : HasDerivAt (fun t : ℝ => elemSym (r + 1) (Function.update y i t))
              (elemSym r y') 0 := hasDerivAt_elemSym_update r y i
          have hDden : HasDerivAt (fun t : ℝ => elemSym (r - 1) (Function.update y i t))
              (elemSym (r - 2) y') 0 := by
            have hEq : r - 1 = (r - 2) + 1 := by omega
            simpa [← hEq] using hasDerivAt_elemSym_update (r - 2) y i
          have hValNum : elemSym (r + 1) (Function.update y i 0) = elemSym (r + 1) y' := by
            rw [elemSym_update_linear]; simp [y']
          have hValDen : elemSym (r - 1) (Function.update y i 0) = elemSym (r - 1) y' := by
            have hEq : r - 1 = (r - 2) + 1 := by omega
            conv_lhs => rw [hEq]
            rw [elemSym_update_linear, ← hEq]; simp [y']
          have hDdiv := hDnum.div hDden (by rw [hValDen]; exact hErm1Pos.ne')
          rw [hValNum, hValDen] at hDdiv
          have hRatioPos : 0 < elemSym (r + 1) (Function.update y i 0) /
              elemSym (r - 1) (Function.update y i 0) := by
            rw [hValNum, hValDen]; exact div_pos hErp1Pos hErm1Pos
          have hDsqrt0 := hDdiv.sqrt hRatioPos.ne'
          have hDsqrt : HasDerivAt (fun t : ℝ => centralElemSymQuot (m + 1) (Function.update y i t))
              ((elemSym r y' * elemSym (r - 1) y' - elemSym (r + 1) y' * elemSym (r - 2) y') /
                elemSym (r - 1) y' ^ 2 /
                (2 * Real.sqrt (elemSym (r + 1) (Function.update y i 0) /
                  elemSym (r - 1) (Function.update y i 0)))) 0 :=
            hDsqrt0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
              unfold centralElemSymQuot; simp [hodd, r])
          set dRatio : ℝ := (elemSym r y' * elemSym (r - 1) y' -
            elemSym (r + 1) y' * elemSym (r - 2) y') / elemSym (r - 1) y' ^ 2
          have hdRatioPos : 0 < dRatio := div_pos hNumPos (sq_pos_of_pos hErm1Pos)
          set dQ : ℝ := dRatio / (2 * Real.sqrt (elemSym (r + 1) (Function.update y i 0) /
            elemSym (r - 1) (Function.update y i 0)))
          have hdQPos : 0 < dQ := div_pos hdRatioPos (by positivity)
          have hDinv := hDsqrt.inv (by rw [hUpdate0]; exact hQpos.ne')
          rw [hUpdate0] at hDinv
          refine ⟨dQ, -dQ / centralElemSymQuot (m + 1) y ^ 2, hdQPos, ?_, hDsqrt, hDinv⟩
          exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hdQPos) (sq_pos_of_pos hQpos)
    exact ⟨hOpen, hHomDom, hNonnegSlice, hPosOn, hAnalyticQ, hAnalyticM, hSlope⟩
  · -- Part 3a: n = 2 vanishes at y_2 = 0
    intro y₁ _
    have hE0 : 0 < elemSym 0 (![y₁, 0] : Fin 2 → ℝ) := by rw [elemSym_zero]; exact zero_lt_one
    have hE2 : elemSym 2 (![y₁, 0] : Fin 2 → ℝ) = 0 := by
      rw [elemSym_split_coord 1 (![y₁, 0] : Fin 2 → ℝ) 1, elemSym_of_gt (by omega : 1 < 2)]
      simp
    rw [centralElemSymQuot_even_eq (r := 1) le_rfl hE0 (by rw [hE2])]
    simp [hE2]
  · -- Part 3b: n = 4 signed non-monotonicity witness (4, -1, -1, 0) ∈ Ω_4
    dsimp only
    set yBad : Fin 4 → ℝ := ![4, -1, -1, 0]
    have hDel : deleteCoord yBad 3 = ![4, -1, -1] := by
      ext j; fin_cases j <;> rfl
    have hE1_del : elemSym 1 (deleteCoord yBad 3) = 2 := by
      rw [hDel, elemSym_one, Fin.sum_univ_three]; norm_num
    have hE2_del : elemSym 2 (deleteCoord yBad 3) = -7 := by
      rw [hDel, elemSym_split_coord 1 _ 0, elemSym_split_coord 1 (deleteCoord _ 0) 0,
        elemSym_of_gt (by omega : 1 < 2), elemSym_one, elemSym_one, zero_add]
      simp [deleteCoord, Fin.sum_univ_two]
      norm_num
    have hE3_del : elemSym 3 (deleteCoord yBad 3) = 4 := by
      rw [hDel, elemSym_split_coord 2 _ 0, elemSym_of_gt (by omega : 2 < 3), zero_add,
        elemSym_split_coord 1 (deleteCoord _ 0) 0, elemSym_of_gt (by omega : 1 < 2), zero_add,
        elemSym_one]
      simp [deleteCoord]
    have hE1_upd : ∀ t : ℝ, elemSym 1 (Function.update yBad 3 t) = 2 + t := by
      intro t
      rw [elemSym_update_linear 0 yBad 3 t, hE1_del, elemSym_zero, mul_one]
    have hE3_upd : ∀ t : ℝ, elemSym 3 (Function.update yBad 3 t) = 4 + t * (-7) := by
      intro t
      rw [elemSym_update_linear 2 yBad 3 t, hE3_del, hE2_del]
    have hUpd0 : Function.update yBad 3 0 = yBad := by
      ext j; fin_cases j <;> rfl
    have hMem : yBad ∈ centralQuotientDomain 4 := by
      unfold centralQuotientDomain
      have h1 : elemSym 1 yBad = 2 := by rw [← hUpd0, hE1_upd 0]; norm_num
      have h3 : elemSym 3 yBad = 4 := by rw [← hUpd0, hE3_upd 0]; norm_num
      norm_num [h1, h3]
    have hD1 : HasDerivAt (fun t : ℝ => elemSym 1 (Function.update yBad 3 t)) 1 0 := by
      have hFn : (fun t : ℝ => elemSym 1 (Function.update yBad 3 t)) = fun t : ℝ => 2 + t :=
        funext hE1_upd
      rw [hFn, hasDerivAt_const_add_iff]
      exact hasDerivAt_id' (0 : ℝ)
    have hD3 : HasDerivAt (fun t : ℝ => elemSym 3 (Function.update yBad 3 t)) (-7) 0 := by
      have hFn : (fun t : ℝ => elemSym 3 (Function.update yBad 3 t)) = fun t : ℝ => 4 + t * (-7) :=
        funext hE3_upd
      rw [hFn, hasDerivAt_const_add_iff]
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (-7 : ℝ)
    have hDr : HasDerivAt
        (fun t : ℝ => elemSym 3 (Function.update yBad 3 t) / elemSym 1 (Function.update yBad 3 t))
        (-9 / 2 : ℝ) 0 := by
      have h := hD3.div hD1 (by rw [hE1_upd 0]; norm_num)
      rw [hE3_upd 0, hE1_upd 0] at h
      convert h using 1
      norm_num
    have hDQ : HasDerivAt (fun t : ℝ => centralElemSymQuot 4 (Function.update yBad 3 t))
        (-9 / (4 * Real.sqrt 2)) 0 := by
      have hVal2 : elemSym 3 (Function.update yBad 3 0) / elemSym 1 (Function.update yBad 3 0) = 2 := by
        rw [hE3_upd 0, hE1_upd 0]; norm_num
      have hSqrt := hDr.sqrt (by rw [hVal2]; norm_num)
      rw [hVal2] at hSqrt
      have hEv : (fun t : ℝ => centralElemSymQuot 4 (Function.update yBad 3 t)) =ᶠ[𝓝 0]
          fun t : ℝ => Real.sqrt (elemSym 3 (Function.update yBad 3 t) /
            elemSym 1 (Function.update yBad 3 t)) := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
          with t ht
        have hE1pos : 0 < elemSym 1 (Function.update yBad 3 t) := by
          rw [hE1_upd t]; linarith [ht.1]
        have hE3nn : 0 ≤ elemSym 3 (Function.update yBad 3 t) := by
          rw [hE3_upd t]; linarith [ht.2]
        exact centralElemSymQuot_even_eq (r := 2) (by omega) hE1pos hE3nn
      have h := hSqrt.congr_of_eventuallyEq hEv
      convert h using 1
      ring
    exact ⟨hMem, hDr, hDQ⟩
  · -- Part 3c: n = 3 negative threshold
    intro y₁ y₂ y₃ hy₁ hy₂
    have hE1 : elemSym 1 (![y₁, y₂, y₃] : Fin 3 → ℝ) = y₁ + y₂ + y₃ := by
      rw [elemSym_one, Fin.sum_univ_three]; simp
    have hE2 : elemSym 2 (![y₁, y₂, y₃] : Fin 3 → ℝ) = y₁ * y₂ + y₃ * (y₁ + y₂) := by
      rw [elemSym_split_coord 1 _ 0, elemSym_split_coord 1 (deleteCoord _ 0) 0,
        elemSym_of_gt (by omega : 1 < 2), elemSym_one, elemSym_one, zero_add]
      simp [deleteCoord, Fin.sum_univ_two]
      ring
    unfold centralQuotientDomain parallelSum
    have hSumPos : 0 < y₁ + y₂ := add_pos hy₁ hy₂
    simp only [Nat.reduceMod, ↓reduceIte, Nat.reduceDiv, Set.mem_ofPred_eq, hE1, hE2]
    constructor
    · rintro ⟨_, h2⟩
      have hEq : y₃ + y₁ * y₂ / (y₁ + y₂) = (y₁ * y₂ + y₃ * (y₁ + y₂)) / (y₁ + y₂) := by
        field_simp; ring
      have h1 : 0 < (y₁ * y₂ + y₃ * (y₁ + y₂)) / (y₁ + y₂) := div_pos h2 hSumPos
      linarith
    · intro h3
      have h2 : 0 < y₁ * y₂ + y₃ * (y₁ + y₂) := by
        have h := mul_lt_mul_of_pos_right h3 hSumPos
        have hL : -(y₁ * y₂ / (y₁ + y₂)) * (y₁ + y₂) = -(y₁ * y₂) := by
          field_simp
        linarith
      refine ⟨?_, h2⟩
      have hNegBound : -(y₁ * y₂ / (y₁ + y₂)) > -(y₁ + y₂) := by
        have hPos : 0 < (y₁ + y₂) ^ 2 - y₁ * y₂ := by nlinarith
        have h1 : y₁ * y₂ / (y₁ + y₂) < y₁ + y₂ := (div_lt_iff₀ hSumPos).mpr (by nlinarith)
        linarith
      linarith

end DualityConcavityMultipleAggregators
