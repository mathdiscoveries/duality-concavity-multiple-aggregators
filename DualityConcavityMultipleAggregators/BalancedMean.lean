/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DualityConcavityMultipleAggregators.OrderStats
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Universal Concave Duality-Breakdown Trade-Off and Balanced-Score Deviation Mean `B_n` (`DualityConcavityMultipleAggregators.BalancedMean`)

Pure-kernel proof of Theorem 11 (`concave_duality_breakdown_tradeoff_and_balanced_mean`):
1. Universal trade-off inequality `D_+(ψ) D_-(ψ)^{1/2} ≥ ((n - k)/(n - 2k)) c_k(ψ)` and
   `Δ_dual(ψ)^{3/2} ≥ ((n - k)/(n - 2k)) c_k(ψ)` for every positive map `ψ` satisfying (S), (H),
   and (C) (without (M) or (N)), via finite averaging over `powersetCard k`.
2. Universal simultaneous sharpness across all `(n, k)` via the Balanced-Score Deviation Mean
   `B_n`: existence, uniqueness, strict coordinatewise monotonicity, concavity, exact self-duality,
   exact survival curve `c_k(B_n) = (n - 2k)_+ / (n - k)`, and continuous unique strictly positive
   extension to `balancedDomain n`.
-/

@[expose] public section

namespace DualityConcavityMultipleAggregators

open scoped ENNReal Topology

/-! ### 1. Finite Superadditivity and Combinatorial Averaging (Theorem 11 Part 1) -/

lemma sum_le_psi_sum_of_superadditive {n : ℕ} {α : Type*} [DecidableEq α]
    {ψ : (Fin n → ℝ) → ℝ} (hSup : IsSuperadditiveOnPos ψ)
    (T : Finset α) (hT : T.Nonempty) (f : α → Fin n → ℝ)
    (hf : ∀ t ∈ T, IsPosVec (f t)) :
    ∑ t ∈ T, ψ (f t) ≤ ψ (fun i => ∑ t ∈ T, f t i) := by
  induction T using Finset.induction_on with
  | empty => exact absurd hT Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [Finset.sum_insert ha]
      have hf_a : IsPosVec (f a) := hf a (Finset.mem_insert_self a s)
      have hf_s : ∀ t ∈ s, IsPosVec (f t) := fun t ht => hf t (Finset.mem_insert_of_mem ht)
      have hSumS_pos : IsPosVec (fun i => ∑ t ∈ s, f t i) := fun i =>
        Finset.sum_pos (fun t ht => hf_s t ht i) hs
      have hIH := ih hs hf_s
      have hStep := hSup (f a) (fun i => ∑ t ∈ s, f t i) hf_a hSumS_pos
      have hFn : (fun i => f a i + ∑ t ∈ s, f t i) = fun i => ∑ t ∈ insert a s, f t i := by
        ext i; rw [Finset.sum_insert ha]
      rw [hFn] at hStep
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp

lemma exists_swap_disjoint_finsets {n : ℕ} (S J : Finset (Fin n))
    (hdisj : Disjoint S J) (hcard : S.card = J.card) :
    ∃ π : Equiv.Perm (Fin n),
      (∀ i ∈ S, π i ∈ J) ∧ (∀ i ∈ J, π i ∈ S) ∧ (∀ i, i ∉ S → i ∉ J → π i = i) := by
  classical
  have heq : Fintype.card S = Fintype.card J := by simp [hcard]
  let e : S ≃ J := Fintype.equivOfCardEq heq
  let f : Fin n → Fin n := fun i =>
    if hS : i ∈ S then (e ⟨i, hS⟩).1
    else if hJ : i ∈ J then (e.symm ⟨i, hJ⟩).1
    else i
  have hf_inv : Function.Involutive f := by
    intro i
    dsimp [f]
    by_cases hS : i ∈ S
    · simp only [hS, ↓reduceDIte]
      have hMemJ : (e ⟨i, hS⟩).1 ∈ J := (e ⟨i, hS⟩).2
      have hNotS : (e ⟨i, hS⟩).1 ∉ S := Finset.disjoint_right.mp hdisj hMemJ
      simp only [hNotS, ↓reduceDIte, hMemJ]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨i, hS⟩)
    · simp only [hS, ↓reduceDIte]
      by_cases hJ : i ∈ J
      · simp only [hJ, ↓reduceDIte]
        have hMemS : (e.symm ⟨i, hJ⟩).1 ∈ S := (e.symm ⟨i, hJ⟩).2
        simp only [hMemS, ↓reduceDIte]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hJ⟩)
      · simp [hS, hJ]
  let π : Equiv.Perm (Fin n) := hf_inv.toPerm f
  refine ⟨π, ?_, ?_, ?_⟩
  · intro i hi
    change f i ∈ J
    simp [f, hi]
  · intro i hi
    have hNotS : i ∉ S := Finset.disjoint_right.mp hdisj hi
    change f i ∈ S
    simp [f, hNotS, hi]
  · intro i hS hJ
    change f i = i
    simp [f, hS, hJ]

lemma card_powersetCard_mem {α : Type*} [DecidableEq α] (A : Finset α) {k : ℕ} (hk : 1 ≤ k)
    {a : α} (ha : a ∈ A) :
    ((A.powersetCard k).filter (fun S => a ∈ S)).card = (A.card - 1).choose (k - 1) := by
  have hBij : ((A.powersetCard k).filter (fun S => a ∈ S)).card =
      ((A.erase a).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun S _ => S.erase a) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, haS⟩
      rcases Finset.mem_powersetCard.mp hSp with ⟨hSub, hCard⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase a hSub, ?_⟩
      rw [Finset.card_erase_of_mem haS, hCard]
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have ha₂ : a ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, hEq]
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hSub, hCard⟩
      have haT : a ∉ T := fun h => (Finset.mem_erase.mp (hSub h)).1 rfl
      refine ⟨insert a T, ?_, Finset.erase_insert haT⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self a T⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact ha
        · exact Finset.erase_subset a A (hSub hxT)
      · rw [Finset.card_insert_of_notMem haT, hCard]; omega
  rw [hBij, Finset.card_powersetCard, Finset.card_erase_of_mem ha]

lemma tradeOff_universal {n : ℕ} (hn : 3 ≤ n) {ψ : (Fin n → ℝ) → ℝ}
    (hPos : IsPosMap ψ) (hSym : IsSymmetric ψ) (hHom : IsPosHomog ψ) (hConc : IsConcaveOnPos ψ)
    {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k < n) :
    ENNReal.ofReal ((((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 2 * (k : ℝ))) * survivalFactor ψ k) ≤
      dualityUpper ψ * (dualityLower ψ) ^ (1 / 2 : ℝ) ∧
    ENNReal.ofReal ((((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 2 * (k : ℝ))) * survivalFactor ψ k) ≤
      (dualDistortion ψ) ^ (3 / 2 : ℝ) ∧
    (dualDistortion ψ = 1 →
      survivalFactor ψ k ≤ ((n : ℝ) - 2 * (k : ℝ)) / ((n : ℝ) - (k : ℝ))) := by
  have hUpos : 0 < dualityUpper ψ := by
    have h1 := dualityUpper_ge_of_pos (ψ := ψ) (isPosVec_onesVec n)
    have hp : 0 < ψ (onesVec n) * ψ (invVec (onesVec n)) :=
      mul_pos (hPos _ (isPosVec_onesVec n)) (hPos _ (isPosVec_invVec (isPosVec_onesVec n)))
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp) h1
  have hLpos : 0 < dualityLower ψ := by
    have h1 := dualityLower_ge_of_pos (ψ := ψ) hPos (isPosVec_onesVec n)
    have hp : 0 < (ψ (onesVec n) * ψ (invVec (onesVec n)))⁻¹ :=
      inv_pos.mpr (mul_pos (hPos _ (isPosVec_onesVec n))
        (hPos _ (isPosVec_invVec (isPosVec_onesVec n))))
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp) h1
  have hMain : ENNReal.ofReal ((((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 2 * (k : ℝ))) * survivalFactor ψ k) ≤
      dualityUpper ψ * (dualityLower ψ) ^ (1 / 2 : ℝ) := by
    by_cases hUTop : dualityUpper ψ = ⊤
    · have hLpowNe : (dualityLower ψ) ^ (1 / 2 : ℝ) ≠ 0 := by
        by_cases hL : dualityLower ψ = ⊤
        · rw [hL, ENNReal.top_rpow_of_pos (by norm_num)]; exact ENNReal.top_ne_zero
        · exact (ENNReal.rpow_pos hLpos hL).ne'
      rw [hUTop, ENNReal.top_mul hLpowNe]
      exact le_top
    · by_cases hLTop : dualityLower ψ = ⊤
      · rw [hLTop, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top hUpos.ne']
        exact le_top
      · set c : ℝ := survivalFactor ψ k
        have hcNonneg : 0 ≤ c := survivalFactor_nonneg hPos (by omega)
        by_cases hc0 : c = 0
        · simp [hc0]
        · have hcPos : 0 < c := lt_of_le_of_ne hcNonneg (Ne.symm hc0)
          set Dp : ℝ := (dualityUpper ψ).toReal
          set Dm : ℝ := (dualityLower ψ).toReal
          have hDpPos : 0 < Dp := ENNReal.toReal_pos hUpos.ne' hUTop
          have hDmPos : 0 < Dm := ENNReal.toReal_pos hLpos.ne' hLTop
          have hDpEq : dualityUpper ψ = ENNReal.ofReal Dp := (ENNReal.ofReal_toReal hUTop).symm
          have hDmEq : dualityLower ψ = ENNReal.ofReal Dm := (ENNReal.ofReal_toReal hLTop).symm
          have hRhsEq : dualityUpper ψ * (dualityLower ψ) ^ (1 / 2 : ℝ) =
              ENNReal.ofReal (Dp * Real.sqrt Dm) := by
            rw [hDpEq, hDmEq, ENNReal.ofReal_rpow_of_pos hDmPos, ← Real.sqrt_eq_rpow,
              ← ENNReal.ofReal_mul hDpPos.le]
          rw [hRhsEq]
          apply ENNReal.ofReal_le_ofReal
          have hSup : IsSuperadditiveOnPos ψ := isSuperadditiveOnPos_of_concave_homog hHom hConc
          -- For every M > 1, prove c ≤ α(M) * Dp * √Dm
          have hForAllM : ∀ M : ℝ, 1 < M →
              c ≤ (((n : ℝ) - 2 * (k : ℝ) + (k : ℝ) * M⁻¹) / ((n : ℝ) - (k : ℝ))) *
                (Dp * Real.sqrt Dm) := by
            intro M hM
            have hMpos : 0 < M := by linarith
            set I₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) < n - k)
            set J : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => n - k ≤ (i : ℕ))
            have hCardI₀ : I₀.card = n - k := by
              have hEq : I₀ = Finset.univ.image (fun i : Fin (n - k) => (⟨i.val, by omega⟩ : Fin n)) := by
                ext j
                simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
                · rintro ⟨i, rfl⟩; exact i.isLt
              rw [hEq, Finset.card_image_of_injective]
              · simp
              · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
            have hCardJ : J.card = k := by
              have hEq : J = Finset.univ.image (fun i : Fin k => (⟨n - k + i.val, by omega⟩ : Fin n)) := by
                ext j
                simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro hj; exact ⟨⟨j.val - (n - k), by omega⟩, by ext; dsimp; omega⟩
                · rintro ⟨i, rfl⟩; dsimp; omega
              rw [hEq, Finset.card_image_of_injective]
              · simp
              · intro a b hab; ext; have := congrArg Fin.val hab; dsimp at this; omega
            set T : Finset (Finset (Fin n)) := I₀.powersetCard k
            have hCardT : T.card = (n - k).choose k := by
              rw [Finset.card_powersetCard, hCardI₀]
            have hCardTpos : 0 < T.card := by
              rw [hCardT]; exact Nat.choose_pos (by omega)
            have hTne : T.Nonempty := Finset.card_pos.mp hCardTpos
            let z : Finset (Fin n) → Fin n → ℝ := fun S i =>
              if i ∈ S then M⁻¹ else if (i : ℕ) < n - k then 1 else M
            have hzPos : ∀ S ∈ T, IsPosVec (z S) := by
              intro S _ i; dsimp [z]; split_ifs <;> positivity
            have hzLower : ∀ S ∈ T, (Real.sqrt Dm)⁻¹ ≤ ψ (z S) := by
              intro S hS
              rcases Finset.mem_powersetCard.mp hS with ⟨hSub, hCardS⟩
              have hDisj : Disjoint S J := by
                rw [Finset.disjoint_left]
                intro i hiS hiJ
                have h1 : (i : ℕ) < n - k := (Finset.mem_filter.mp (hSub hiS)).2
                have h2 : n - k ≤ (i : ℕ) := (Finset.mem_filter.mp hiJ).2
                omega
              obtain ⟨π, hπSJ, hπJS, hπFix⟩ := exists_swap_disjoint_finsets S J hDisj (by omega)
              have hInvEq : invVec (z S) = z S ∘ π := by
                ext i
                simp only [invVec, z, Function.comp_apply]
                by_cases hiS : i ∈ S
                · have hπJ : π i ∈ J := hπSJ i hiS
                  have hπNotS : π i ∉ S := Finset.disjoint_right.mp hDisj hπJ
                  have hπGe : ¬ ((π i : ℕ) < n - k) := by
                    have := (Finset.mem_filter.mp hπJ).2; omega
                  simp [hiS, hπNotS, hπGe]
                · by_cases hiLt : (i : ℕ) < n - k
                  · have hiNotJ : i ∉ J := by
                      intro h; have := (Finset.mem_filter.mp h).2; omega
                    rw [hπFix i hiS hiNotJ]
                    simp [hiS, hiLt]
                  · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
                    have hπS : π i ∈ S := hπJS i hiJ
                    simp [hiS, hiLt, hπS]
              have hPsiInv : ψ (invVec (z S)) = ψ (z S) := by
                rw [hInvEq]; exact hSym π (z S) (hzPos S hS)
              have hProdLe : (ψ (z S) * ψ (invVec (z S)))⁻¹ ≤ Dm := by
                have h1 := dualityLower_ge_of_pos (ψ := ψ) hPos (hzPos S hS)
                have h2 := ENNReal.toReal_mono hLTop h1
                have hp : 0 ≤ (ψ (z S) * ψ (invVec (z S)))⁻¹ :=
                  inv_nonneg.mpr (mul_nonneg (hPos _ (hzPos S hS)).le
                    (hPos _ (isPosVec_invVec (hzPos S hS))).le)
                rwa [ENNReal.toReal_ofReal hp] at h2
              rw [hPsiInv, ← sq] at hProdLe
              have hSqGe : Dm⁻¹ ≤ ψ (z S) ^ 2 := by
                have h1 := inv_anti₀ (inv_pos.mpr (sq_pos_of_pos (hPos _ (hzPos S hS)))) hProdLe
                rwa [inv_inv] at h1
              have hSqrt := Real.sqrt_le_sqrt hSqGe
              rw [Real.sqrt_inv, Real.sqrt_sq (hPos _ (hzPos S hS)).le] at hSqrt
              exact hSqrt
            set α : ℝ := ((n : ℝ) - 2 * (k : ℝ) + (k : ℝ) * M⁻¹) / ((n : ℝ) - (k : ℝ))
            have hαPos : 0 < α := by
              have h1 : (0 : ℝ) < (n : ℝ) - 2 * (k : ℝ) := by
                have : (2 * k : ℝ) < (n : ℝ) := by exact_mod_cast h2k
                linarith
              have h2 : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
                have : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
                linarith
              dsimp [α]; positivity
            set L : ℝ := M / α
            have hLpos' : 0 < L := div_pos hMpos hαPos
            have hAvgVec : (fun i : Fin n => ((T.card : ℝ)⁻¹) * ∑ S ∈ T, z S i) =
                fun i => α * dropVec n k L i := by
              ext i
              have hTne0 : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCardTpos.ne'
              by_cases hi : (i : ℕ) < n - k
              · have hiMem : i ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
                have hSumVal : ∑ S ∈ T, z S i =
                    (((n - k - 1).choose (k - 1) : ℕ) : ℝ) * M⁻¹ +
                    (((n - k).choose k - (n - k - 1).choose (k - 1) : ℕ) : ℝ) := by
                  have hTerm : ∀ S ∈ T, z S i = if i ∈ S then M⁻¹ else 1 := by
                    intro S _; simp [z, hi]
                  rw [Finset.sum_congr rfl hTerm, Finset.sum_ite]
                  have hC1 : (T.filter (fun S => i ∈ S)).card = (n - k - 1).choose (k - 1) := by
                    have := card_powersetCard_mem I₀ hk1 hiMem
                    rwa [hCardI₀] at this
                  have hC2 : (T.filter (fun S => i ∉ S)).card =
                      (n - k).choose k - (n - k - 1).choose (k - 1) := by
                    have hAdd := Finset.card_filter_add_card_filter_not (s := T) (p := fun S => i ∈ S)
                    omega
                  simp [hC1, hC2]
                have hChooseId : k * (n - k).choose k = (n - k) * (n - k - 1).choose (k - 1) := by
                  have h1 : n - k = (n - k - 1) + 1 := by omega
                  have h2 : k = (k - 1) + 1 := by omega
                  have h := Nat.add_one_mul_choose_eq (n - k - 1) (k - 1)
                  rw [← h1, ← h2] at h
                  linarith
                have hChooseLe : (n - k - 1).choose (k - 1) ≤ (n - k).choose k := by
                  have h1 : (n - k - 1).choose (k - 1) * (n - k) ≤ (n - k).choose k * (n - k) := by
                    have : k ≤ n - k := by omega
                    nlinarith [hChooseId]
                  exact Nat.le_of_mul_le_mul_right h1 (by omega)
                rw [hSumVal, hCardT]
                simp only [dropVec, hi, ↓reduceIte, mul_one]
                have hChooseReal : (k : ℝ) * ((n - k).choose k : ℝ) =
                    ((n : ℝ) - (k : ℝ)) * (((n - k - 1).choose (k - 1) : ℕ) : ℝ) := by
                  have hCast : ((k * (n - k).choose k : ℕ) : ℝ) =
                      (((n - k) * (n - k - 1).choose (k - 1) : ℕ) : ℝ) := by exact_mod_cast hChooseId
                  push_cast at hCast
                  rw [Nat.cast_sub (by omega)] at hCast
                  exact hCast
                have hSubReal : (((n - k).choose k - (n - k - 1).choose (k - 1) : ℕ) : ℝ) =
                    ((n - k).choose k : ℝ) - (((n - k - 1).choose (k - 1) : ℕ) : ℝ) :=
                  Nat.cast_sub hChooseLe
                rw [hSubReal]
                have hChNe : ((n - k).choose k : ℝ) ≠ 0 := by
                  rw [← hCardT]; exact hTne0
                have hnkNe : (n : ℝ) - (k : ℝ) ≠ 0 := by
                  have : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
                  linarith
                dsimp [α]
                field_simp
                nlinarith [hChooseReal]
              · have hTerm : ∀ S ∈ T, z S i = M := by
                  intro S hS
                  have hiNotS : i ∉ S := fun h => by
                    have hSub := (Finset.mem_powersetCard.mp hS).1
                    have := (Finset.mem_filter.mp (hSub h)).2
                    exact hi this
                  simp [z, hi, hiNotS]
                rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul,
                  ← mul_assoc, inv_mul_cancel₀ hTne0, one_mul]
                simp only [dropVec, hi, ↓reduceIte]
                dsimp [L]
                exact (mul_div_cancel₀ M hαPos.ne').symm
            have hAvgBound : (Real.sqrt Dm)⁻¹ ≤ α * ψ (dropVec n k L) := by
              have hSumLe := sum_le_psi_sum_of_superadditive hSup T hTne z hzPos
              have hSumGe : (T.card : ℝ) * (Real.sqrt Dm)⁻¹ ≤ ∑ S ∈ T, ψ (z S) := by
                calc (T.card : ℝ) * (Real.sqrt Dm)⁻¹
                    = ∑ _S ∈ T, (Real.sqrt Dm)⁻¹ := by simp
                  _ ≤ ∑ S ∈ T, ψ (z S) := Finset.sum_le_sum hzLower
              have hComb : (T.card : ℝ) * (Real.sqrt Dm)⁻¹ ≤ ψ (fun i => ∑ S ∈ T, z S i) :=
                le_trans hSumGe hSumLe
              have hTposR : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hCardTpos
              have hSumPos : IsPosVec (fun i => ∑ S ∈ T, z S i) := fun i =>
                Finset.sum_pos (fun S hS => hzPos S hS i) hTne
              have hScaled := mul_le_mul_of_nonneg_left hComb (inv_nonneg.mpr hTposR.le)
              rw [← mul_assoc, inv_mul_cancel₀ hTposR.ne', one_mul,
                ← hHom (T.card : ℝ)⁻¹ _ (inv_pos.mpr hTposR) hSumPos] at hScaled
              rw [hAvgVec, hHom α (dropVec n k L) hαPos (isPosVec_dropVec (by omega) hLpos')] at hScaled
              exact hScaled
            have hProdDrop : ψ (dropVec n k L) * ψ (dropVec n k L⁻¹) ≤ Dp := by
              have hInvDrop : invVec (dropVec n k L) = dropVec n k L⁻¹ := by
                ext i; unfold invVec dropVec; split_ifs <;> simp
              have h1 := dualityUpper_ge_of_pos (ψ := ψ) (y := dropVec n k L)
                (isPosVec_dropVec (by omega) hLpos')
              have h2 := ENNReal.toReal_mono hUTop h1
              have hp : 0 ≤ ψ (dropVec n k L) * ψ (invVec (dropVec n k L)) :=
                mul_nonneg (hPos _ (isPosVec_dropVec (by omega) hLpos')).le
                  (hPos _ (isPosVec_invVec (isPosVec_dropVec (by omega) hLpos'))).le
              rw [ENNReal.toReal_ofReal hp, hInvDrop] at h2
              exact h2
            have hcLeDrop : c ≤ ψ (dropVec n k L⁻¹) :=
              survivalFactor_le_of_pos hPos (by omega) (inv_pos.mpr hLpos')
            have hDropPos : 0 < ψ (dropVec n k L) := hPos _ (isPosVec_dropVec (by omega) hLpos')
            have hChain : (Real.sqrt Dm)⁻¹ * c ≤ α * Dp := by
              calc (Real.sqrt Dm)⁻¹ * c
                  ≤ (α * ψ (dropVec n k L)) * ψ (dropVec n k L⁻¹) :=
                    mul_le_mul hAvgBound hcLeDrop hcPos.le (mul_nonneg hαPos.le hDropPos.le)
                _ = α * (ψ (dropVec n k L) * ψ (dropVec n k L⁻¹)) := by ring
                _ ≤ α * Dp := mul_le_mul_of_nonneg_left hProdDrop hαPos.le
            have hSqrtPos : 0 < Real.sqrt Dm := Real.sqrt_pos.mpr hDmPos
            have hMul := mul_le_mul_of_nonneg_left hChain hSqrtPos.le
            rw [← mul_assoc, mul_inv_cancel₀ hSqrtPos.ne', one_mul] at hMul
            linarith
          -- Let M -> +infty
          have hnkPos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
            have : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
            linarith
          have hn2kPos : (0 : ℝ) < (n : ℝ) - 2 * (k : ℝ) := by
            have : (2 * k : ℝ) < (n : ℝ) := by exact_mod_cast h2k
            linarith
          have hBoundC : c ≤ (((n : ℝ) - 2 * (k : ℝ)) / ((n : ℝ) - (k : ℝ))) * (Dp * Real.sqrt Dm) := by
            by_contra hlt
            push Not at hlt
            set gap : ℝ := c - (((n : ℝ) - 2 * (k : ℝ)) / ((n : ℝ) - (k : ℝ))) * (Dp * Real.sqrt Dm)
            have hGapPos : 0 < gap := by linarith
            set K : ℝ := (k : ℝ) / ((n : ℝ) - (k : ℝ)) * (Dp * Real.sqrt Dm)
            have hKpos : 0 < K := by
              have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
              dsimp [K]; positivity
            set M : ℝ := max 2 (2 * K / gap)
            have hMgt1 : 1 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
            have hMpos : 0 < M := by linarith
            have hKM : K * M⁻¹ < gap := by
              have hMge : 2 * K / gap ≤ M := le_max_right _ _
              have h1 : 2 * K ≤ gap * M := by
                have := (div_le_iff₀ hGapPos).mp hMge
                linarith
              have h2 : K * M⁻¹ ≤ gap / 2 := by
                rw [mul_inv_le_iff₀ hMpos]
                linarith
              linarith
            have hMbound := hForAllM M hMgt1
            have hEq : (((n : ℝ) - 2 * (k : ℝ) + (k : ℝ) * M⁻¹) / ((n : ℝ) - (k : ℝ))) *
                (Dp * Real.sqrt Dm) =
                (((n : ℝ) - 2 * (k : ℝ)) / ((n : ℝ) - (k : ℝ))) * (Dp * Real.sqrt Dm) + K * M⁻¹ := by
              dsimp [K]; ring
            rw [hEq] at hMbound
            linarith
          have hDiv := mul_le_mul_of_nonneg_left hBoundC (div_nonneg hnkPos.le hn2kPos.le)
          have hCancel : (((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 2 * (k : ℝ))) *
              ((((n : ℝ) - 2 * (k : ℝ)) / ((n : ℝ) - (k : ℝ))) * (Dp * Real.sqrt Dm)) =
              Dp * Real.sqrt Dm := by
            have h2k' : (n : ℝ) - (k : ℝ) * 2 ≠ 0 := by linarith
            field_simp [hnkPos.ne', hn2kPos.ne', h2k']
          linarith
  have hDelta : ENNReal.ofReal ((((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 2 * (k : ℝ))) * survivalFactor ψ k) ≤
      (dualDistortion ψ) ^ (3 / 2 : ℝ) := by
    have hUle : dualityUpper ψ ≤ dualDistortion ψ := le_max_left _ _
    have hLle : dualityLower ψ ≤ dualDistortion ψ := le_max_right _ _
    have hRpow : (dualityLower ψ) ^ (1 / 2 : ℝ) ≤ (dualDistortion ψ) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hLle (by norm_num)
    have hProdLe : dualityUpper ψ * (dualityLower ψ) ^ (1 / 2 : ℝ) ≤
        dualDistortion ψ * (dualDistortion ψ) ^ (1 / 2 : ℝ) :=
      mul_le_mul' hUle hRpow
    have hExp : dualDistortion ψ * (dualDistortion ψ) ^ (1 / 2 : ℝ) =
        (dualDistortion ψ) ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
        ENNReal.rpow_add_of_nonneg (1 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num),
        ENNReal.rpow_one]
    rw [← hExp]
    exact le_trans hMain hProdLe
  refine ⟨hMain, hDelta, ?_⟩
  intro h1
  rw [h1, ENNReal.one_rpow] at hDelta
  have hnkPos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
    linarith
  have hn2kPos : (0 : ℝ) < (n : ℝ) - 2 * (k : ℝ) := by
    have : (2 * k : ℝ) < (n : ℝ) := by exact_mod_cast h2k
    linarith
  have hLe1 : (((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 2 * (k : ℝ))) * survivalFactor ψ k ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hDelta
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by
      have := survivalFactor_nonneg hPos (by omega : k ≤ n); positivity)] at h
    exact h
  have hMul := mul_le_mul_of_nonneg_left hLe1 (div_nonneg hn2kPos.le hnkPos.le)
  have hCancel : (((n : ℝ) - 2 * (k : ℝ)) / ((n : ℝ) - (k : ℝ))) *
      ((((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 2 * (k : ℝ))) * survivalFactor ψ k) =
      survivalFactor ψ k := by
    field_simp
  linarith

/-! ### 2. Score Function `h` and Balanced-Score Deviation Mean `B_n` (Theorem 11 Part 2) -/

lemma balancedScore_zero : balancedScore 0 = -1 := by
  simp [balancedScore]

lemma balancedScore_one : balancedScore 1 = 0 := by
  simp [balancedScore]

lemma balancedScore_inv {u : ℝ} (hu : 0 < u) :
    balancedScore u⁻¹ = -balancedScore u := by
  unfold balancedScore
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · have h1 : ¬ (u⁻¹ ≤ 1) := by
      push Not; exact one_lt_inv₀ hu |>.mpr hlt
    simp [hlt.le, h1]
  · simp
  · have h1 : ¬ (u ≤ 1) := not_le.mpr hgt
    have h2 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgt.le
    simp [h1, h2]

lemma balancedScore_strictMonoOn : StrictMonoOn balancedScore (Set.Ici (0 : ℝ)) := by
  intro u hu v hv huv
  unfold balancedScore
  split_ifs with h1 h2 h2
  · linarith
  · push Not at h2
    have h3 : v⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
    linarith
  · push Not at h1
    linarith
  · push Not at h1 h2
    have h3 : v⁻¹ < u⁻¹ := inv_strictAnti₀ (by linarith) huv
    linarith

-- Clean pointwise continuity of balancedScore everywhere on ℝ (using continuousAt):
lemma balancedScore_continuousAt (u : ℝ) : ContinuousAt balancedScore u := by
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · have hev : balancedScore =ᶠ[𝓝 u] fun x => x - 1 := by
      filter_upwards [eventually_lt_nhds hlt] with x hx
      simp [balancedScore, hx.le]
    exact (continuousAt_id.sub continuousAt_const).congr hev.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (by linarith), ?_⟩
    intro x hx
    rw [Real.dist_eq, balancedScore_one, sub_zero]
    rw [Real.dist_eq] at hx
    have hx1 : |x - 1| < 1 / 2 := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : |x - 1| < ε / 2 := lt_of_lt_of_le hx (min_le_right _ _)
    have hxPos : 1 / 2 < x := by linarith [(abs_lt.mp hx1).1]
    unfold balancedScore
    split_ifs with hle
    · linarith
    · push Not at hle
      have hnonneg : 0 ≤ 1 - x⁻¹ := by
        have : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hle.le
        linarith
      rw [abs_of_nonneg hnonneg]
      have hDiff : 1 - x⁻¹ = (x - 1) / x := by field_simp
      rw [hDiff]
      have hle' : (x - 1) / x ≤ x - 1 := div_le_self (by linarith) hle.le
      have hxSub : x - 1 < ε / 2 := by linarith [(abs_lt.mp hx2).2]
      linarith
  · have hev : balancedScore =ᶠ[𝓝 u] fun x => 1 - x⁻¹ := by
      filter_upwards [eventually_gt_nhds hgt] with x hx
      simp [balancedScore, not_le.mpr hx]
    exact (continuousAt_const.sub (continuousAt_inv₀ (by linarith))).congr hev.symm

lemma balancedScore_le_sub_one {x : ℝ} (_hx : 0 ≤ x) : balancedScore x ≤ x - 1 := by
  unfold balancedScore
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hxpos : 0 < x := by linarith
    have hDiff : (x - 1) - (1 - x⁻¹) = (x - 1) ^ 2 / x := by field_simp
    have hNonneg : 0 ≤ (x - 1) ^ 2 / x := by positivity
    linarith

lemma balancedScore_le_tangent_gt_one {x w : ℝ} (_hx : 0 ≤ x) (hw : 1 < w) :
    balancedScore x ≤ (1 - w⁻¹) + w⁻¹ ^ 2 * (x - w) := by
  have hwpos : 0 < w := by linarith
  unfold balancedScore
  split_ifs with h
  · have hDiff : ((1 - w⁻¹) + w⁻¹ ^ 2 * (x - w)) - (x - 1) =
        ((w - 1) ^ 2 + (1 - x) * (w ^ 2 - 1)) / w ^ 2 := by
      field_simp; ring
    have hNum : 0 ≤ (w - 1) ^ 2 + (1 - x) * (w ^ 2 - 1) := by nlinarith
    have hNonneg : 0 ≤ ((w - 1) ^ 2 + (1 - x) * (w ^ 2 - 1)) / w ^ 2 := by positivity
    linarith
  · push Not at h
    have hxpos : 0 < x := by linarith
    have hDiff : ((1 - w⁻¹) + w⁻¹ ^ 2 * (x - w)) - (1 - x⁻¹) =
        (x - w) ^ 2 / (x * w ^ 2) := by
      field_simp; ring
    have hNonneg : 0 ≤ (x - w) ^ 2 / (x * w ^ 2) := by positivity
    linarith

lemma balancedScore_concave {θ u v : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    θ * balancedScore u + (1 - θ) * balancedScore v ≤
      balancedScore (θ * u + (1 - θ) * v) := by
  set w : ℝ := θ * u + (1 - θ) * v
  have h1θ : 0 ≤ 1 - θ := by linarith
  by_cases hw : w ≤ 1
  · have hEq : balancedScore w = w - 1 := by simp [balancedScore, hw]
    rw [hEq]
    have h1 := balancedScore_le_sub_one hu
    have h2 := balancedScore_le_sub_one hv
    have h3 : θ * balancedScore u + (1 - θ) * balancedScore v ≤ θ * (u - 1) + (1 - θ) * (v - 1) := by
      nlinarith
    have h4 : θ * (u - 1) + (1 - θ) * (v - 1) = w - 1 := by dsimp [w]; ring
    linarith
  · push Not at hw
    have hEq : balancedScore w = 1 - w⁻¹ := by simp [balancedScore, not_le.mpr hw]
    rw [hEq]
    have h1 := balancedScore_le_tangent_gt_one hu hw
    have h2 := balancedScore_le_tangent_gt_one hv hw
    have h3 : θ * balancedScore u + (1 - θ) * balancedScore v ≤
        θ * ((1 - w⁻¹) + w⁻¹ ^ 2 * (u - w)) + (1 - θ) * ((1 - w⁻¹) + w⁻¹ ^ 2 * (v - w)) := by
      nlinarith
    have h4 : θ * ((1 - w⁻¹) + w⁻¹ ^ 2 * (u - w)) +
        (1 - θ) * ((1 - w⁻¹) + w⁻¹ ^ 2 * (v - w)) = 1 - w⁻¹ := by
      dsimp [w]; ring
    linarith

lemma balancedScoreSum_strictAntiOn {n : ℕ} {y : Fin n → ℝ}
    (hy : IsNonnegVec y) (hne : (posIdx y).Nonempty) :
    StrictAntiOn (balancedScoreSum y) (Set.Ioi (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ h12
  simp only [Set.mem_Ioi] at ht₁ ht₂
  unfold balancedScoreSum
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀Pos : 0 < y i₀ := (Finset.mem_filter.mp hi₀).2
  refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · intro i _
    have hle : y i / t₂ ≤ y i / t₁ := by
      rcases eq_or_lt_of_le (hy i) with h0 | hp
      · simp [← h0]
      · exact (div_lt_div_of_pos_left hp ht₁ h12).le
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact (balancedScore_strictMonoOn (div_nonneg (hy i) ht₂.le) (div_nonneg (hy i) ht₁.le) hlt).le
  · have hlt : y i₀ / t₂ < y i₀ / t₁ := div_lt_div_of_pos_left hi₀Pos ht₁ h12
    exact balancedScore_strictMonoOn (div_nonneg (hy i₀) ht₂.le) (div_nonneg (hy i₀) ht₁.le) hlt

lemma balancedScoreSum_continuousOn_Ioi {n : ℕ} (y : Fin n → ℝ) :
    ContinuousOn (balancedScoreSum y) (Set.Ioi (0 : ℝ)) := by
  intro t ht
  simp only [Set.mem_Ioi] at ht
  have hAt : ContinuousAt (balancedScoreSum y) t := by
    unfold balancedScoreSum ContinuousAt
    exact tendsto_finsetSum Finset.univ fun i _ =>
      (balancedScore_continuousAt (y i / t)).comp (continuousAt_const.div continuousAt_id ht.ne')
  exact hAt.continuousWithinAt

lemma balancedDeviationMean_exists_unique_on_domain {n : ℕ} (hn : 2 ≤ n)
    {y : Fin n → ℝ} (hy : y ∈ balancedDomain n) :
    ∃! t : ℝ, 0 < t ∧ balancedScoreSum y t = 0 := by
  rcases hy with ⟨hNonneg, hMaj⟩
  set P := posIdx y
  have hPpos : 0 < P.card := by omega
  have hPne : P.Nonempty := Finset.card_pos.mp hPpos
  -- Minimum and maximum positive coordinate
  obtain ⟨iMin, hiMinP, hMin⟩ := Finset.exists_min_image P y hPne
  obtain ⟨iMax, hiMaxP, hMax⟩ := Finset.exists_max_image P y hPne
  set a : ℝ := y iMin
  set b : ℝ := y iMax
  have haPos : 0 < a := (Finset.mem_filter.mp hiMinP).2
  have hbPos : 0 < b := (Finset.mem_filter.mp hiMaxP).2
  have hab : a ≤ b := hMin iMax hiMaxP
  set tLo : ℝ := a / (2 * (P.card : ℝ))
  set tHi : ℝ := 2 * b
  have htLoPos : 0 < tLo := by positivity
  have htLoLtA : tLo < a := by
    dsimp [tLo]
    rw [div_lt_iff₀ (by positivity)]
    have hP1 : (1 : ℝ) ≤ (P.card : ℝ) := Nat.one_le_cast.mpr hPpos
    nlinarith
  have htLoLeHi : tLo ≤ tHi := by linarith
  -- At tLo: balancedScoreSum y tLo > 0
  have hPosLo : 0 < balancedScoreSum y tLo := by
    unfold balancedScoreSum
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => 0 < y i)]
    have hPosPart : (P.card : ℝ) * (1 - tLo / a) ≤ ∑ i ∈ P, balancedScore (y i / tLo) := by
      calc (P.card : ℝ) * (1 - tLo / a)
          = ∑ _i ∈ P, (1 - tLo / a) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ P, balancedScore (y i / tLo) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hyiGe : a ≤ y i := hMin i hi
          have hyiGt : 1 < y i / tLo := (one_lt_div htLoPos).mpr (lt_of_lt_of_le htLoLtA hyiGe)
          have hVal : balancedScore (y i / tLo) = 1 - tLo / y i := by
            simp [balancedScore, not_le.mpr hyiGt, inv_div]
          rw [hVal]
          have hDivLe : tLo / y i ≤ tLo / a :=
            div_le_div_of_nonneg_left htLoPos.le haPos hyiGe
          linarith
    have hZeroPart : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ 0 < y i),
        balancedScore (y i / tLo) = -(((n - P.card : ℕ) : ℝ)) := by
      have hTerm : ∀ i ∈ Finset.univ.filter (fun i : Fin n => ¬ 0 < y i),
          balancedScore (y i / tLo) = -1 := by
        intro i hi
        have hle0 : y i ≤ 0 := not_lt.mp (Finset.mem_filter.mp hi).2
        have h0 : y i = 0 := le_antisymm hle0 (hNonneg i)
        simp [h0, balancedScore_zero]
      have hCardZ : (Finset.univ.filter (fun i : Fin n => ¬ 0 < y i)).card = n - P.card := by
        have hAdd := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => 0 < y i)
        simp only [Finset.card_univ, Fintype.card_fin] at hAdd
        change P.card + (Finset.univ.filter (fun i : Fin n => ¬ 0 < y i)).card = n at hAdd
        omega
      rw [Finset.sum_congr rfl hTerm, Finset.sum_const, hCardZ, nsmul_eq_mul]
      ring
    change 0 < (∑ i ∈ P, balancedScore (y i / tLo)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ 0 < y i), balancedScore (y i / tLo)
    rw [hZeroPart]
    have hPcardLeN : P.card ≤ n := by
      have := Finset.card_le_univ P; simpa using this
    rw [Nat.cast_sub hPcardLeN]
    have hSimp : (P.card : ℝ) * (1 - tLo / a) = (P.card : ℝ) - 1 / 2 := by
      dsimp [tLo]
      have hPne0 : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPpos.ne'
      field_simp
    have hMajR : (n : ℝ) + 1 ≤ 2 * (P.card : ℝ) := by exact_mod_cast hMaj
    linarith
  -- At tHi: balancedScoreSum y tHi < 0
  have hNegHi : balancedScoreSum y tHi < 0 := by
    unfold balancedScoreSum
    have hTerm : ∀ i : Fin n, balancedScore (y i / tHi) ≤ -(1 / 2 : ℝ) := by
      intro i
      have hyLeB : y i ≤ b := by
        by_cases hp : 0 < y i
        · exact hMax i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
        · linarith [not_lt.mp hp]
      have hDivLe : y i / tHi ≤ 1 / 2 := by
        dsimp [tHi]
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hLe1 : y i / tHi ≤ 1 := by linarith
      simp [balancedScore, hLe1]
      linarith
    have hSumLe : ∑ i : Fin n, balancedScore (y i / tHi) ≤ -((n : ℝ) / 2) := by
      calc ∑ i : Fin n, balancedScore (y i / tHi)
          ≤ ∑ _i : Fin n, -(1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => hTerm i
        _ = -((n : ℝ) / 2) := by simp; ring
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  -- IVT on [tLo, tHi]
  have hContIcc : ContinuousOn (balancedScoreSum y) (Set.Icc tLo tHi) :=
    (balancedScoreSum_continuousOn_Ioi y).mono fun t ht => lt_of_lt_of_le htLoPos ht.1
  have hZeroMem : (0 : ℝ) ∈ Set.Icc (balancedScoreSum y tHi) (balancedScoreSum y tLo) :=
    ⟨hNegHi.le, hPosLo.le⟩
  obtain ⟨t₀, ht₀Icc, ht₀Eq⟩ := intermediate_value_Icc' htLoLeHi hContIcc hZeroMem
  have ht₀Pos : 0 < t₀ := lt_of_lt_of_le htLoPos ht₀Icc.1
  refine ⟨t₀, ⟨ht₀Pos, ht₀Eq⟩, ?_⟩
  intro t ⟨htPos, htEq⟩
  have hAnti := balancedScoreSum_strictAntiOn hNonneg hPne
  rcases lt_trichotomy t t₀ with hlt | heq | hgt
  · have := hAnti htPos ht₀Pos hlt; linarith
  · exact heq
  · have := hAnti ht₀Pos htPos hgt; linarith

lemma balancedDeviationMean_spec {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ} (hy : y ∈ balancedDomain n) :
    0 < balancedDeviationMean n y ∧
    balancedScoreSum y (balancedDeviationMean n y) = 0 ∧
    ∀ t : ℝ, 0 < t → balancedScoreSum y t = 0 → t = balancedDeviationMean n y := by
  obtain ⟨t₀, ⟨ht₀Pos, ht₀Eq⟩, hUniq⟩ := balancedDeviationMean_exists_unique_on_domain hn hy
  have hSpec : 0 < balancedDeviationMean n y ∧ balancedScoreSum y (balancedDeviationMean n y) = 0 :=
    Classical.epsilon_spec (p := fun t : ℝ => 0 < t ∧ balancedScoreSum y t = 0) ⟨t₀, ht₀Pos, ht₀Eq⟩
  refine ⟨hSpec.1, hSpec.2, ?_⟩
  intro t htPos htEq
  rw [hUniq t ⟨htPos, htEq⟩, hUniq (balancedDeviationMean n y) hSpec]

lemma isPosVec_mem_balancedDomain {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ} (hy : IsPosVec y) :
    y ∈ balancedDomain n := by
  refine ⟨fun i => (hy i).le, ?_⟩
  have hEq : posIdx y = Finset.univ := by
    ext i; simp [posIdx, hy i]
  rw [hEq, Finset.card_univ, Fintype.card_fin]
  omega

lemma balancedDeviationMean_eq_of_root {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hy : y ∈ balancedDomain n) {t : ℝ} (ht : 0 < t) (hroot : balancedScoreSum y t = 0) :
    balancedDeviationMean n y = t :=
  ((balancedDeviationMean_spec hn hy).2.2 t ht hroot).symm

lemma balancedDeviationMean_dropVec_exact {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    balancedDeviationMean n (dropVec n k ε) =
      (((n : ℝ) - 2 * (k : ℝ)) +
        Real.sqrt (((n : ℝ) - 2 * (k : ℝ)) ^ 2 + 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * ε)) /
      (2 * ((n : ℝ) - (k : ℝ))) := by
  set A : ℝ := (n : ℝ) - (k : ℝ)
  set B : ℝ := (n : ℝ) - 2 * (k : ℝ)
  set K : ℝ := (k : ℝ)
  have hApos : 0 < A := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    dsimp [A]; linarith
  have hKpos : 0 < K := Nat.cast_pos.mpr (by omega)
  set D : ℝ := B ^ 2 + 4 * K * A * ε
  have hDpos : 0 < D := by dsimp [D]; positivity
  set t : ℝ := (B + Real.sqrt D) / (2 * A)
  have hSqrtGtAbs : |B| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_lt_sqrt (sq_nonneg B)
    dsimp [D]; nlinarith [mul_pos (mul_pos hKpos hApos) hε0]
  have htPos : 0 < t := by
    dsimp [t]
    have h1 : -B < Real.sqrt D := lt_of_le_of_lt (neg_le_abs B) hSqrtGtAbs
    exact div_pos (by linarith) (by positivity)
  have hQuad : A * t ^ 2 - B * t - K * ε = 0 := by
    have hSq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
    dsimp [t]
    have hAne : A ≠ 0 := hApos.ne'
    field_simp
    dsimp [D] at hSq
    nlinarith [hSq]
  -- Show ε < t < 1 using the quadratic
  have hABK : A - B = K := by dsimp [A, B, K]; ring
  have htGtEps : ε < t := by
    by_contra hle
    push Not at hle
    have h1 : A * t ^ 2 - B * t - K * ε < 0 := by
      have hQuadAtEps : A * ε ^ 2 - B * ε - K * ε = A * ε * (ε - 1) := by
        dsimp [A, B, K]; ring
      have hDiff : (A * t ^ 2 - B * t - K * ε) - (A * ε ^ 2 - B * ε - K * ε) =
          (t - ε) * (A * (t + ε) - B) := by ring
      -- Wait: directly! A * t^2 - B * t - K * ε = t * (A * t - B) - K * ε.
      -- Easier: check 2*A*ε - B < √D!
      have h2 : 2 * A * ε - B < Real.sqrt D := by
        by_cases hneg : 2 * A * ε - B ≤ 0
        · linarith [Real.sqrt_pos.mpr hDpos]
        · push Not at hneg
          rw [← Real.sqrt_sq hneg.le]
          apply Real.sqrt_lt_sqrt (sq_nonneg _)
          have hExp : D - (2 * A * ε - B) ^ 2 = 4 * A * ε * (1 - ε) * A := by
            dsimp [D, A, B, K]; ring
          have hPos : 0 < 4 * A * ε * (1 - ε) * A := by
            have : 0 < 1 - ε := by linarith
            positivity
          linarith
      dsimp [t] at hle
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * A)).mp hle
      linarith
    linarith
  have htLt1 : t < 1 := by
    dsimp [t]
    rw [div_lt_iff₀ (by positivity)]
    have hPos : 0 < 2 * A - B := by dsimp [A, B]; linarith
    have hLt : Real.sqrt D < 2 * A - B := by
      rw [← Real.sqrt_sq hPos.le]
      apply Real.sqrt_lt_sqrt hDpos.le
      have hExp : (2 * A - B) ^ 2 - D = 4 * K * A * (1 - ε) := by
        dsimp [D, A, B, K]; ring
      have hPos2 : 0 < 4 * K * A * (1 - ε) := by
        have : 0 < 1 - ε := by linarith
        positivity
      linarith
    linarith
  -- Now evaluate balancedScoreSum (dropVec n k ε) t = 0
  have hRoot : balancedScoreSum (dropVec n k ε) t = 0 := by
    unfold balancedScoreSum
    have h1t : 1 < t⁻¹ := by rw [← one_div]; exact (one_lt_div htPos).mpr htLt1
    have hεt : ε / t ≤ 1 := (div_le_one htPos).mpr htGtEps.le
    have hTerm : ∀ i : Fin n, balancedScore (dropVec n k ε i / t) =
        if (i : ℕ) < n - k then 1 - t else ε / t - 1 := by
      intro i
      unfold dropVec balancedScore
      by_cases hi : (i : ℕ) < n - k
      · simp only [hi, ↓reduceIte, one_div, not_le.mpr h1t, inv_inv]
      · simp only [hi, ↓reduceIte, hεt]
    rw [Finset.sum_congr rfl fun i _ => hTerm i, Finset.sum_ite]
    have hCard1 : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < n - k)).card = n - k := by
      have hEq : Finset.univ.filter (fun i : Fin n => (i : ℕ) < n - k) =
          Finset.univ.image (fun i : Fin (n - k) => (⟨i.val, by omega⟩ : Fin n)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [hEq, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    have hCard2 : (Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < n - k)).card = k := by
      have hAdd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => (i : ℕ) < n - k)
      simp only [Finset.card_univ, Fintype.card_fin, hCard1] at hAdd
      omega
    simp only [Finset.sum_const, hCard1, hCard2, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega)]
    change A * (1 - t) + K * (ε / t - 1) = 0
    have hEq : A * (1 - t) + K * (ε / t - 1) = -(A * t ^ 2 - B * t - K * ε) / t := by
      have htne : t ≠ 0 := htPos.ne'
      dsimp [A, B, K]
      field_simp; ring
    rw [hEq, hQuad, neg_zero, zero_div]
  exact balancedDeviationMean_eq_of_root hn
    (isPosVec_mem_balancedDomain hn (isPosVec_dropVec hkn.le hε0)) htPos hRoot

/-- Theorem 11 (`concave_duality_breakdown_tradeoff_and_balanced_mean`, Universal Concave Duality-Breakdown Trade-Off and Simultaneous Sharpness via `B_n`). -/
theorem concave_duality_breakdown_tradeoff_and_balanced_mean :
    (∀ (n : ℕ), 3 ≤ n → ∀ ψ : (Fin n → ℝ) → ℝ,
      IsPosMap ψ → IsSymmetric ψ → IsPosHomog ψ → IsConcaveOnPos ψ →
      ∀ k : ℕ, 1 ≤ k → 2 * k < n →
        ENNReal.ofReal ((((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 2 * (k : ℝ))) * survivalFactor ψ k) ≤
          dualityUpper ψ * (dualityLower ψ) ^ (1 / 2 : ℝ) ∧
        ENNReal.ofReal ((((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 2 * (k : ℝ))) * survivalFactor ψ k) ≤
          (dualDistortion ψ) ^ (3 / 2 : ℝ) ∧
        (dualDistortion ψ = 1 →
          survivalFactor ψ k ≤ ((n : ℝ) - 2 * (k : ℝ)) / ((n : ℝ) - (k : ℝ)))) ∧
    (∀ (n : ℕ), 2 ≤ n →
      (∀ y : Fin n → ℝ, IsPosVec y →
        0 < balancedDeviationMean n y ∧
        balancedScoreSum y (balancedDeviationMean n y) = 0 ∧
        ∀ t : ℝ, 0 < t → balancedScoreSum y t = 0 → t = balancedDeviationMean n y) ∧
      IsConcaveYieldAggregator (balancedDeviationMean n) ∧
      IsStrictMonoCoordOnPos (balancedDeviationMean n) ∧
      dualDistortion (balancedDeviationMean n) = 1 ∧
      (∀ k : ℕ, 1 ≤ k → k < n →
        survivalFactor (balancedDeviationMean n) k =
          max (((n : ℝ) - 2 * (k : ℝ)) / ((n : ℝ) - (k : ℝ))) 0) ∧
      survivalFactor (balancedDeviationMean n) n = 0 ∧
      (∀ y ∈ balancedDomain n,
        0 < balancedDeviationMean n y ∧
        balancedScoreSum y (balancedDeviationMean n y) = 0 ∧
        ∀ t : ℝ, 0 < t → balancedScoreSum y t = 0 → t = balancedDeviationMean n y) ∧
      ContinuousOn (balancedDeviationMean n) (balancedDomain n)) := by
  constructor
  · intro n hn ψ hPos hSym hHom hConc k hk1 h2k
    exact tradeOff_universal hn hPos hSym hHom hConc hk1 h2k
  · intro n hn
    have hDomSpec : ∀ y ∈ balancedDomain n,
        0 < balancedDeviationMean n y ∧
        balancedScoreSum y (balancedDeviationMean n y) = 0 ∧
        ∀ t : ℝ, 0 < t → balancedScoreSum y t = 0 → t = balancedDeviationMean n y :=
      fun y hy => balancedDeviationMean_spec hn hy
    have hPosSpec : ∀ y : Fin n → ℝ, IsPosVec y →
        0 < balancedDeviationMean n y ∧
        balancedScoreSum y (balancedDeviationMean n y) = 0 ∧
        ∀ t : ℝ, 0 < t → balancedScoreSum y t = 0 → t = balancedDeviationMean n y :=
      fun y hy => hDomSpec y (isPosVec_mem_balancedDomain hn hy)
    have hPos : IsPosMap (balancedDeviationMean n) := fun y hy => (hPosSpec y hy).1
    have hSym : IsSymmetric (balancedDeviationMean n) := by
      intro π y hy
      have hSpec := hPosSpec y hy
      apply balancedDeviationMean_eq_of_root hn (isPosVec_mem_balancedDomain hn (isPosVec_comp_perm hy π))
        hSpec.1
      unfold balancedScoreSum
      rw [← hSpec.2.1]
      exact Equiv.sum_comp π (fun i => balancedScore (y i / balancedDeviationMean n y))
    have hHom : IsPosHomog (balancedDeviationMean n) := by
      intro c y hc hy
      have hSpec := hPosSpec y hy
      apply balancedDeviationMean_eq_of_root hn
        (isPosVec_mem_balancedDomain hn (isPosVec_const_mul hc hy))
        (mul_pos hc hSpec.1)
      unfold balancedScoreSum
      rw [← hSpec.2.1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_div_mul_left _ _ hc.ne']
    have hStrictMono : IsStrictMonoCoordOnPos (balancedDeviationMean n) := by
      intro y z hy hz hle ⟨i₀, hi₀⟩
      have hSpecY := hPosSpec y hy
      have hSpecZ := hPosSpec z hz
      set ty := balancedDeviationMean n y
      set tz := balancedDeviationMean n z
      have hSumGt : 0 < balancedScoreSum z ty := by
        rw [← hSpecY.2.1]
        unfold balancedScoreSum
        refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · intro i _
          have hd : y i / ty ≤ z i / ty := div_le_div_of_nonneg_right (hle i) hSpecY.1.le
          rcases eq_or_lt_of_le hd with heq | hlt
          · rw [heq]
          · exact (balancedScore_strictMonoOn (div_nonneg (hy i).le hSpecY.1.le)
              (div_nonneg (hz i).le hSpecY.1.le) hlt).le
        · exact balancedScore_strictMonoOn (div_nonneg (hy i₀).le hSpecY.1.le)
            (div_nonneg (hz i₀).le hSpecY.1.le) (div_lt_div_of_pos_right hi₀ hSpecY.1)
      by_contra hNotLt
      push Not at hNotLt
      have hAnti := balancedScoreSum_strictAntiOn (fun i => (hz i).le)
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hz i₀⟩⟩
      rcases eq_or_lt_of_le hNotLt with hEq | hLt
      · rw [← hEq] at hSumGt; linarith [hSpecZ.2.1]
      · have := hAnti hSpecZ.1 hSpecY.1 hLt; linarith [hSpecZ.2.1]
    have hMono : IsMonotoneOnPos (balancedDeviationMean n) := by
      intro y z hy hz hle
      by_cases heq : y = z
      · rw [heq]
      · have hex : ∃ i, y i < z i := by
          by_contra hno; push Not at hno
          exact heq (funext fun i => le_antisymm (hle i) (hno i))
        exact (hStrictMono y z hy hz hle hex).le
    have hNorm : IsNormalized (balancedDeviationMean n) := by
      apply balancedDeviationMean_eq_of_root hn (isPosVec_mem_balancedDomain hn (isPosVec_onesVec n))
        zero_lt_one
      simp [balancedScoreSum, onesVec, balancedScore_one]
    have hSup : IsSuperadditiveOnPos (balancedDeviationMean n) := by
      intro u v hu hv
      have hSpecU := hPosSpec u hu
      have hSpecV := hPosSpec v hv
      have hSpecUV := hPosSpec (fun i => u i + v i) (isPosVec_add hu hv)
      set a := balancedDeviationMean n u
      set b := balancedDeviationMean n v
      have ha : 0 < a := hSpecU.1
      have hb : 0 < b := hSpecV.1
      have hab : 0 < a + b := add_pos ha hb
      set θ : ℝ := a / (a + b)
      have hθ0 : 0 ≤ θ := div_nonneg ha.le hab.le
      have hθ1 : θ ≤ 1 := (div_le_one hab).mpr (by linarith)
      have h1θ : 1 - θ = b / (a + b) := by dsimp [θ]; field_simp; ring
      have hSumGe : 0 ≤ balancedScoreSum (fun i => u i + v i) (a + b) := by
        have hTerm : ∀ i : Fin n,
            θ * balancedScore (u i / a) + (1 - θ) * balancedScore (v i / b) ≤
            balancedScore ((u i + v i) / (a + b)) := by
          intro i
          have hComb : θ * (u i / a) + (1 - θ) * (v i / b) = (u i + v i) / (a + b) := by
            rw [h1θ]; dsimp [θ]; field_simp
          rw [← hComb]
          exact balancedScore_concave hθ0 hθ1 (div_nonneg (hu i).le ha.le)
            (div_nonneg (hv i).le hb.le)
        calc (0 : ℝ)
            = θ * balancedScoreSum u a + (1 - θ) * balancedScoreSum v b := by
              rw [hSpecU.2.1, hSpecV.2.1]; ring
          _ = ∑ i : Fin n, (θ * balancedScore (u i / a) + (1 - θ) * balancedScore (v i / b)) := by
              unfold balancedScoreSum
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ ∑ i : Fin n, balancedScore ((u i + v i) / (a + b)) :=
              Finset.sum_le_sum fun i _ => hTerm i
      by_contra hlt
      push Not at hlt
      have hAnti := balancedScoreSum_strictAntiOn (fun i => (isPosVec_add hu hv i).le)
        ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPosVec_add hu hv ⟨0, by omega⟩⟩⟩
      have := hAnti hSpecUV.1 hab hlt
      linarith [hSpecUV.2.1]
    have hConc : IsConcaveOnPos (balancedDeviationMean n) :=
      isConcaveOnPos_of_superadditive_homog hHom hSup
    have hSelfDual : ∀ y : Fin n → ℝ, IsPosVec y →
        balancedDeviationMean n y * balancedDeviationMean n (invVec y) = 1 := by
      intro y hy
      have hSpec := hPosSpec y hy
      have hInvEq : balancedDeviationMean n (invVec y) = (balancedDeviationMean n y)⁻¹ := by
        apply balancedDeviationMean_eq_of_root hn
          (isPosVec_mem_balancedDomain hn (isPosVec_invVec hy)) (inv_pos.mpr hSpec.1)
        unfold balancedScoreSum
        have hTerm : ∀ i : Fin n,
            balancedScore (invVec y i / (balancedDeviationMean n y)⁻¹) =
            -balancedScore (y i / balancedDeviationMean n y) := by
          intro i
          have hEq : invVec y i / (balancedDeviationMean n y)⁻¹ = (y i / balancedDeviationMean n y)⁻¹ := by
            unfold invVec; field_simp [hSpec.1.ne', (hy i).ne']
          rw [hEq]
          exact balancedScore_inv (div_pos (hy i) hSpec.1)
        rw [Finset.sum_congr rfl fun i _ => hTerm i, Finset.sum_neg_distrib]
        change -balancedScoreSum y (balancedDeviationMean n y) = 0
        rw [hSpec.2.1, neg_zero]
      rw [hInvEq, mul_inv_cancel₀ hSpec.1.ne']
    have hDual1 : dualDistortion (balancedDeviationMean n) = 1 :=
      dualDistortion_eq_one_of_selfDual hPos hSelfDual
    have hSurvK : ∀ k : ℕ, 1 ≤ k → k < n →
        survivalFactor (balancedDeviationMean n) k =
          max (((n : ℝ) - 2 * (k : ℝ)) / ((n : ℝ) - (k : ℝ))) 0 := by
      intro k hk1 hkn
      set A : ℝ := (n : ℝ) - (k : ℝ)
      set B : ℝ := (n : ℝ) - 2 * (k : ℝ)
      set K : ℝ := (k : ℝ)
      have hApos : 0 < A := by
        have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
        dsimp [A]; linarith
      have hKpos : 0 < K := Nat.cast_pos.mpr (by omega)
      set target : ℝ := max (B / A) 0
      have hTargetEq : target = (B + |B|) / (2 * A) := by
        dsimp [target]
        by_cases hB : 0 ≤ B
        · rw [abs_of_nonneg hB, max_eq_left (div_nonneg hB hApos.le)]
          field_simp; ring
        · push Not at hB
          rw [abs_of_neg hB, max_eq_right (div_nonpos_of_nonpos_of_nonneg hB.le hApos.le)]
          ring
      apply survivalFactor_eq_of_tendsto_ge hkn.le target
      · intro ε hε
        by_cases hε1 : ε < 1
        · rw [balancedDeviationMean_dropVec_exact hn hk1 hkn hε hε1, hTargetEq]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hSqrt : |B| ≤ Real.sqrt (B ^ 2 + 4 * K * A * ε) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith [mul_pos (mul_pos hKpos hApos) hε])
          linarith
        · push Not at hε1
          have hge1 : 1 ≤ balancedDeviationMean n (dropVec n k ε) := by
            have hle : ∀ i : Fin n, onesVec n i ≤ dropVec n k ε i := by
              intro i; unfold onesVec dropVec; split_ifs; exact le_rfl; exact hε1
            have hN' : balancedDeviationMean n (onesVec n) = 1 := hNorm
            simpa [hN'] using hMono _ _ (isPosVec_onesVec n) (isPosVec_dropVec hkn.le hε) hle
          have hTargetLe1 : target ≤ 1 := by
            dsimp [target]
            refine max_le ?_ zero_le_one
            rw [div_le_one hApos]
            dsimp [A, B]; linarith
          exact le_trans hTargetLe1 hge1
      · intro δ hδ
        set ε : ℝ := min (1 / 2) (A * δ ^ 2 / (2 * K))
        have hεPos : 0 < ε := lt_min (by norm_num) (by positivity)
        have hεLt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        refine ⟨ε, hεPos, ?_⟩
        rw [balancedDeviationMean_dropVec_exact hn hk1 hkn hεPos hεLt1, hTargetEq]
        have hSqrtLt : Real.sqrt (B ^ 2 + 4 * K * A * ε) < |B| + 2 * A * δ := by
          have hRhsPos : 0 ≤ |B| + 2 * A * δ := by positivity
          rw [← Real.sqrt_sq hRhsPos]
          apply Real.sqrt_lt_sqrt (by positivity)
          have hSqAbs : |B| ^ 2 = B ^ 2 := sq_abs B
          have hεBnd : 4 * K * A * ε ≤ 2 * A ^ 2 * δ ^ 2 := by
            have h1 : ε ≤ A * δ ^ 2 / (2 * K) := min_le_right _ _
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * K * A)
            have hEq : 4 * K * A * (A * δ ^ 2 / (2 * K)) = 2 * A ^ 2 * δ ^ 2 := by
              field_simp; ring
            linarith
          have hAbsNonneg : 0 ≤ |B| := abs_nonneg B
          have hCross : 0 ≤ |B| * (A * δ) := mul_nonneg hAbsNonneg (mul_pos hApos hδ).le
          nlinarith [sq_pos_of_pos (mul_pos hApos hδ)]
        have hDivLt : (B + Real.sqrt (B ^ 2 + 4 * K * A * ε)) / (2 * A) <
            (B + (|B| + 2 * A * δ)) / (2 * A) :=
          div_lt_div_of_pos_right (by linarith) (by positivity)
        have hSimp : (B + (|B| + 2 * A * δ)) / (2 * A) = (B + |B|) / (2 * A) + δ := by
          field_simp; ring
        linarith
    have hSurvN : survivalFactor (balancedDeviationMean n) n = 0 := by
      apply survivalFactor_eq_of_tendsto_ge le_rfl 0
      · intro ε hε; exact (hPos _ (isPosVec_dropVec le_rfl hε)).le
      · intro δ hδ
        refine ⟨δ / 2, by linarith, ?_⟩
        have hDropEq : dropVec n n (δ / 2) = fun i => (δ / 2) * onesVec n i := by
          ext i; simp [dropVec, onesVec]
        rw [hDropEq, hHom (δ / 2) (onesVec n) (by linarith) (isPosVec_onesVec n), hNorm]
        linarith
    have hCont : ContinuousOn (balancedDeviationMean n) (balancedDomain n) := by
      rw [Metric.continuousOn_iff]
      intro y₀ hy₀ ε hε
      have hSpec0 := hDomSpec y₀ hy₀
      set t₀ := balancedDeviationMean n y₀
      have ht₀ : 0 < t₀ := hSpec0.1
      set t₁ : ℝ := max (t₀ / 2) (t₀ - ε / 2)
      set t₂ : ℝ := t₀ + ε / 2
      have ht₁Pos : 0 < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ht₁Lt : t₁ < t₀ := max_lt (by linarith) (by linarith)
      have ht₂Gt : t₀ < t₂ := by dsimp [t₂]; linarith
      have ht₂Pos : 0 < t₂ := by linarith
      have hPne0 : (posIdx y₀).Nonempty := Finset.card_pos.mp (by have := hy₀.2; omega)
      have hAnti0 := balancedScoreSum_strictAntiOn hy₀.1 hPne0
      have hSum1Pos : 0 < balancedScoreSum y₀ t₁ := by
        have := hAnti0 ht₁Pos ht₀ ht₁Lt; linarith [hSpec0.2.1]
      have hSum2Neg : balancedScoreSum y₀ t₂ < 0 := by
        have := hAnti0 ht₀ ht₂Pos ht₂Gt; linarith [hSpec0.2.1]
      -- Continuity of y ↦ balancedScoreSum y t for fixed t > 0
      have hContY : ∀ t : ℝ, 0 < t → Continuous (fun y : Fin n → ℝ => balancedScoreSum y t) := by
        intro t ht
        unfold balancedScoreSum
        refine continuous_finsetSum Finset.univ fun i _ => ?_
        have hBS : Continuous balancedScore :=
          continuous_iff_continuousAt.mpr balancedScore_continuousAt
        have hDiv : Continuous (fun y : Fin n → ℝ => y i / t) :=
          Continuous.div (continuous_apply i) continuous_const fun _ => ht.ne'
        exact hBS.comp hDiv
      have hOpen1 : IsOpen {y : Fin n → ℝ | 0 < balancedScoreSum y t₁} :=
        isOpen_lt continuous_const (hContY t₁ ht₁Pos)
      have hOpen2 : IsOpen {y : Fin n → ℝ | balancedScoreSum y t₂ < 0} :=
        isOpen_lt (hContY t₂ ht₂Pos) continuous_const
      obtain ⟨δ₁, hδ₁Pos, hBall1⟩ := Metric.isOpen_iff.mp hOpen1 y₀ hSum1Pos
      obtain ⟨δ₂, hδ₂Pos, hBall2⟩ := Metric.isOpen_iff.mp hOpen2 y₀ hSum2Neg
      refine ⟨min δ₁ δ₂, lt_min hδ₁Pos hδ₂Pos, ?_⟩
      intro y hy hdist
      have h1 : 0 < balancedScoreSum y t₁ :=
        hBall1 (lt_of_lt_of_le hdist (min_le_left _ _))
      have h2 : balancedScoreSum y t₂ < 0 :=
        hBall2 (lt_of_lt_of_le hdist (min_le_right _ _))
      have hSpecY := hDomSpec y hy
      have hPneY : (posIdx y).Nonempty := Finset.card_pos.mp (by have := hy.2; omega)
      have hAntiY := balancedScoreSum_strictAntiOn hy.1 hPneY
      have hGt1 : t₁ < balancedDeviationMean n y := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq] at hSpecY; linarith [hSpecY.2.1]
        · have := hAntiY hSpecY.1 ht₁Pos hlt; linarith [hSpecY.2.1]
      have hLt2 : balancedDeviationMean n y < t₂ := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [← heq] at hSpecY; linarith [hSpecY.2.1]
        · have := hAntiY ht₂Pos hSpecY.1 hlt; linarith [hSpecY.2.1]
      rw [Real.dist_eq, abs_lt]
      have ht₁Ge : t₀ - ε / 2 ≤ t₁ := le_max_right _ _
      constructor
      · linarith
      · dsimp [t₂] at hLt2; linarith
    exact ⟨hPosSpec, ⟨⟨hPos, hSym, hHom, hMono, hNorm⟩, hConc⟩, hStrictMono, hDual1,
      hSurvK, hSurvN, hDomSpec, hCont⟩

end DualityConcavityMultipleAggregators
