/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DualityConcavityMultipleAggregators.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Order Statistics, L-Estimators, and Lower-Tail CVaR Primitives (`DualityConcavityMultipleAggregators.OrderStats`)

Reusable pure-kernel infrastructure for nondecreasing order statistics `orderStat`, inversion
reversal `(y⁻¹)_{(j)} = 1 / y_{(n - 1 - j)}`, permutation invariance, coordinatewise monotonicity,
lower-tail sum minimality, Abel-summation rearrangement inequality for antitone weights, and
axiomatic properties of `lEstimator` and `cvar`.
-/

@[expose] public section

namespace DualityConcavityMultipleAggregators

open scoped ENNReal

/-! ### 1. Basic Vector & Axiom Helpers -/

lemma isPosVec_onesVec (n : ℕ) : IsPosVec (onesVec n) :=
  fun _ => zero_lt_one

lemma isPosVec_invVec {n : ℕ} {y : Fin n → ℝ} (hy : IsPosVec y) : IsPosVec (invVec y) :=
  fun i => inv_pos.mpr (hy i)

lemma invVec_invVec {n : ℕ} {y : Fin n → ℝ} (_hy : ∀ i, y i ≠ 0) : invVec (invVec y) = y := by
  ext i; exact inv_inv (y i)

lemma invVec_onesVec (n : ℕ) : invVec (onesVec n) = onesVec n := by
  ext i; simp [invVec, onesVec]

lemma isPosVec_comp_perm {n : ℕ} {y : Fin n → ℝ} (hy : IsPosVec y) (π : Equiv.Perm (Fin n)) :
    IsPosVec (y ∘ π) :=
  fun i => hy (π i)

lemma isPosVec_const_mul {n : ℕ} {c : ℝ} {y : Fin n → ℝ} (hc : 0 < c) (hy : IsPosVec y) :
    IsPosVec (fun i => c * y i) :=
  fun i => mul_pos hc (hy i)

lemma isPosVec_add {n : ℕ} {u v : Fin n → ℝ} (hu : IsPosVec u) (hv : IsPosVec v) :
    IsPosVec (fun i => u i + v i) :=
  fun i => add_pos (hu i) (hv i)

lemma isPosVec_convex_comb {n : ℕ} {θ : ℝ} {u v : Fin n → ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hu : IsPosVec u) (hv : IsPosVec v) :
    IsPosVec (fun i => θ * u i + (1 - θ) * v i) := by
  intro i
  rcases eq_or_lt_of_le hθ0 with rfl | hpos
  · simp [hv i]
  · have h1 : 0 ≤ (1 - θ) * v i := mul_nonneg (by linarith) (hv i).le
    have h2 : 0 < θ * u i := mul_pos hpos (hu i)
    linarith

lemma isPosVec_dropVec {n k : ℕ} (_hkn : k ≤ n) {ε : ℝ} (hε : 0 < ε) :
    IsPosVec (dropVec n k ε) := by
  intro i
  unfold dropVec
  split_ifs
  · exact zero_lt_one
  · exact hε

lemma isConcaveOnPos_of_superadditive_homog {n : ℕ} {ψ : (Fin n → ℝ) → ℝ}
    (hH : IsPosHomog ψ) (hSup : IsSuperadditiveOnPos ψ) : IsConcaveOnPos ψ := by
  intro θ u v hθ0 hθ1 hu hv
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos
  · simp
  · rcases eq_or_lt_of_le hθ1 with rfl | hθlt1
    · simp
    · have h1θ : 0 < 1 - θ := by linarith
      have h1 := hSup (fun i => θ * u i) (fun i => (1 - θ) * v i)
        (isPosVec_const_mul hθpos hu) (isPosVec_const_mul h1θ hv)
      rw [hH θ u hθpos hu, hH (1 - θ) v h1θ hv] at h1
      exact h1

lemma isSuperadditiveOnPos_of_concave_homog {n : ℕ} {ψ : (Fin n → ℝ) → ℝ}
    (hH : IsPosHomog ψ) (hC : IsConcaveOnPos ψ) : IsSuperadditiveOnPos ψ := by
  intro u v hu hv
  have h := hC (1 / 2) u v (by norm_num) (by norm_num) hu hv
  have hhalf : (fun i => (1 / 2 : ℝ) * u i + (1 - 1 / 2) * v i) =
      fun i => (1 / 2 : ℝ) * (u i + v i) := by
    ext i; ring
  rw [hhalf, hH (1 / 2) (fun i => u i + v i) (by norm_num) (isPosVec_add hu hv)] at h
  linarith

/-! ### 2. Fundamental Order-Statistic Identities -/

lemma orderStat_monotone {n : ℕ} (y : Fin n → ℝ) : Monotone (orderStat y) :=
  Tuple.monotone_sort y

lemma card_filter_le_comp_perm {n : ℕ} (f : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (a : ℝ) :
    (Finset.univ.filter fun i : Fin n => f (σ i) ≤ a).card =
    (Finset.univ.filter fun i : Fin n => f i ≤ a).card := by
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa using hj

lemma eq_of_monotone_of_perm {n : ℕ} {f g : Fin n → ℝ}
    (hf : Monotone f) (hg : Monotone g) (σ : Equiv.Perm (Fin n)) (h : g = f ∘ σ) :
    g = f := by
  ext j
  have hiff : ∀ a : ℝ, g j ≤ a ↔ f j ≤ a := by
    intro a
    rw [← Tuple.lt_card_le_iff_apply_le_of_monotone hg,
      ← Tuple.lt_card_le_iff_apply_le_of_monotone hf, h]
    change (j : ℕ) < (Finset.univ.filter fun i : Fin n => f (σ i) ≤ a).card ↔
      (j : ℕ) < (Finset.univ.filter fun i : Fin n => f i ≤ a).card
    rw [card_filter_le_comp_perm]
  exact le_antisymm ((hiff (f j)).mpr le_rfl) ((hiff (g j)).mp le_rfl)

lemma orderStat_eq_of_monotone {n : ℕ} {y : Fin n → ℝ} (hy : Monotone y) :
    orderStat y = y :=
  eq_of_monotone_of_perm hy (orderStat_monotone y) (Tuple.sort y) rfl

lemma orderStat_comp_perm {n : ℕ} (y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    orderStat (y ∘ π) = orderStat y := by
  refine eq_of_monotone_of_perm (orderStat_monotone y) (orderStat_monotone (y ∘ π))
    ((Tuple.sort (y ∘ π)).trans (π.trans (Tuple.sort y).symm)) ?_
  ext j
  simp [orderStat]

lemma orderStat_pos {n : ℕ} {y : Fin n → ℝ} (hy : IsPosVec y) : IsPosVec (orderStat y) :=
  fun j => hy (Tuple.sort y j)

lemma orderStat_const_mul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (y : Fin n → ℝ) :
    orderStat (fun i => c * y i) = fun j => c * orderStat y j := by
  have hMono : Monotone (fun j => c * orderStat y j) :=
    fun _ _ hij => mul_le_mul_of_nonneg_left (orderStat_monotone y hij) hc
  refine (eq_of_monotone_of_perm (orderStat_monotone (fun i => c * y i)) hMono
    ((Tuple.sort y).trans (Tuple.sort (fun i => c * y i)).symm) ?_).symm
  ext j
  simp [orderStat]

lemma orderStat_onesVec (n : ℕ) : orderStat (onesVec n) = onesVec n :=
  orderStat_eq_of_monotone monotone_const

lemma orderStat_invVec {n : ℕ} {y : Fin n → ℝ} (hy : IsPosVec y) :
    orderStat (invVec y) = fun j => (orderStat y j.rev)⁻¹ := by
  have hMono : Monotone (fun j : Fin n => (orderStat y j.rev)⁻¹) := by
    intro j₁ j₂ h12
    have hrev : j₂.rev ≤ j₁.rev := Fin.rev_le_rev.mpr h12
    have hle : orderStat y j₂.rev ≤ orderStat y j₁.rev := orderStat_monotone y hrev
    exact inv_anti₀ (orderStat_pos hy j₂.rev) hle
  refine (eq_of_monotone_of_perm (orderStat_monotone (invVec y)) hMono
    (Fin.revPerm.trans ((Tuple.sort y).trans (Tuple.sort (invVec y)).symm)) ?_).symm
  ext j
  simp [orderStat, invVec]

lemma orderStat_mono_vec {n : ℕ} {y z : Fin n → ℝ} (hle : ∀ i, y i ≤ z i) :
    ∀ j : Fin n, orderStat y j ≤ orderStat z j := by
  intro j
  set a : ℝ := orderStat z j
  rw [← Tuple.lt_card_le_iff_apply_le_of_monotone (orderStat_monotone y)]
  have hj : (j : ℕ) < (Finset.univ.filter fun i : Fin n => orderStat z i ≤ a).card :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone (orderStat_monotone z)).mpr le_rfl
  have hcard_y : (Finset.univ.filter fun i : Fin n => orderStat y i ≤ a).card =
      (Finset.univ.filter fun i : Fin n => y i ≤ a).card :=
    card_filter_le_comp_perm y (Tuple.sort y) a
  have hcard_z : (Finset.univ.filter fun i : Fin n => orderStat z i ≤ a).card =
      (Finset.univ.filter fun i : Fin n => z i ≤ a).card :=
    card_filter_le_comp_perm z (Tuple.sort z) a
  rw [hcard_y]
  rw [hcard_z] at hj
  refine lt_of_lt_of_le hj (Finset.card_le_card ?_)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact le_trans (hle i) hi

lemma orderStat_dropVec_of_le_one {n k : ℕ} (hkn : k ≤ n) {ε : ℝ} (hε : ε ≤ 1) (j : Fin n) :
    orderStat (dropVec n k ε) j = if (j : ℕ) < k then ε else 1 := by
  set g : Fin n → ℝ := fun j => if (j : ℕ) < k then ε else 1
  have hgMono : Monotone g := by
    intro j₁ j₂ h12
    dsimp [g]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hε
    · omega
    · exact le_rfl
  -- dropVec n k ε ∘ Fin.revPerm equals g!
  have hPerm : g = dropVec n k ε ∘ Fin.revPerm := by
    ext j
    dsimp [g, dropVec, Fin.revPerm]
    have hrev : (j.rev : ℕ) = n - 1 - (j : ℕ) := by have := Fin.val_rev j; omega
    have hjlt : (j : ℕ) < n := j.isLt
    split_ifs with h1 h2 h2
    · omega
    · rfl
    · rfl
    · omega
  have hEq : orderStat (dropVec n k ε) = g := by
    rw [← orderStat_comp_perm (dropVec n k ε) Fin.revPerm, ← hPerm]
    exact orderStat_eq_of_monotone hgMono
  exact congr_fun hEq j

lemma orderStat_dropVec_of_one_le {n k : ℕ} (_hkn : k ≤ n) {ε : ℝ} (hε : 1 ≤ ε) (j : Fin n) :
    orderStat (dropVec n k ε) j = dropVec n k ε j := by
  have hMono : Monotone (dropVec n k ε) := by
    intro j₁ j₂ h12
    dsimp [dropVec]
    have h12' : (j₁ : ℕ) ≤ (j₂ : ℕ) := h12
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hε
    · omega
    · exact le_rfl
  exact congr_fun (orderStat_eq_of_monotone hMono) j

/-! ### 3. Lower-Tail Sum Minimality and Rearrangement Inequality -/

lemma sum_filter_orderStat_le_perm {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < m), orderStat y j ≤
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < m), y (π j) := by
  cases m with
  | zero => simp
  | succ m' =>
    set I : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => (j : ℕ) < m' + 1)
    set σ := Tuple.sort y
    set S : Finset (Fin n) := I.image σ
    set T : Finset (Fin n) := I.image π
    have hLHS : ∑ j ∈ I, orderStat y j = ∑ i ∈ S, y i := by
      rw [Finset.sum_image (fun a _ b _ h => σ.injective h)]
      rfl
    have hRHS : ∑ j ∈ I, y (π j) = ∑ i ∈ T, y i := by
      rw [Finset.sum_image (fun a _ b _ h => π.injective h)]
    rw [hLHS, hRHS]
    have hcardS : S.card = I.card := Finset.card_image_of_injective I σ.injective
    have hcardT : T.card = I.card := Finset.card_image_of_injective I π.injective
    have hcardDiff : (S \ T).card = (T \ S).card := by
      have h1 : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
      have h2 : (T \ S).card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm] at h2
      omega
    set piv : ℝ := orderStat y ⟨m', by omega⟩
    have hS_le : ∀ i ∈ S \ T, y i ≤ piv := by
      intro i hi
      have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
      rcases Finset.mem_image.mp hiS with ⟨j, hjI, rfl⟩
      have hj : (j : ℕ) < m' + 1 := (Finset.mem_filter.mp hjI).2
      have hle : j ≤ ⟨m', by omega⟩ := by
        change (j : ℕ) ≤ m'; omega
      exact orderStat_monotone y hle
    have hT_ge : ∀ i ∈ T \ S, piv ≤ y i := by
      intro i hi
      have hiNotS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      set j : Fin n := σ.symm i
      have hjNotI : j ∉ I := by
        intro hjI
        exact hiNotS (Finset.mem_image.mpr ⟨j, hjI, σ.apply_symm_apply i⟩)
      have hjge : m' + 1 ≤ (j : ℕ) := by
        by_contra hlt
        push Not at hlt
        exact hjNotI (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      have hle : (⟨m', by omega⟩ : Fin n) ≤ j := by
        change m' ≤ (j : ℕ); omega
      have hmono := orderStat_monotone y hle
      simpa [orderStat, j, piv, σ] using hmono
    have hDiffLe : ∑ i ∈ S \ T, y i ≤ ∑ i ∈ T \ S, y i := by
      calc ∑ i ∈ S \ T, y i
          ≤ ∑ _i ∈ S \ T, piv := Finset.sum_le_sum hS_le
        _ = ((S \ T).card : ℝ) * piv := by simp
        _ = ((T \ S).card : ℝ) * piv := by rw [hcardDiff]
        _ = ∑ _i ∈ T \ S, piv := by simp
        _ ≤ ∑ i ∈ T \ S, y i := Finset.sum_le_sum hT_ge
    have hSplitS : ∑ i ∈ S, y i = (∑ i ∈ S \ T, y i) + ∑ i ∈ S ∩ T, y i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
    have hSplitT : ∑ i ∈ T, y i = (∑ i ∈ T \ S, y i) + ∑ i ∈ T ∩ S, y i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
    rw [hSplitS, hSplitT, Finset.inter_comm T S]
    linarith

lemma abel_sum_fin {m : ℕ} (w z : Fin (m + 1) → ℝ) :
    ∑ j : Fin (m + 1), w j * z j =
      w (Fin.last m) * (∑ j : Fin (m + 1), z j) +
      ∑ k : Fin m, (w k.castSucc - w k.succ) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (j : ℕ) < (k : ℕ) + 1), z j := by
  induction m with
  | zero =>
    simp [Fin.last]
  | succ m ih =>
    let w' : Fin (m + 1) → ℝ := fun j => w j.castSucc
    let z' : Fin (m + 1) → ℝ := fun j => z j.castSucc
    have hIH := ih w' z'
    rw [Fin.sum_univ_castSucc, hIH]
    rw [Fin.sum_univ_castSucc (f := fun k : Fin (m + 1) =>
      (w k.castSucc - w k.succ) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (j : ℕ) < (k : ℕ) + 1), z j)]
    have hTail : ∀ k : Fin m,
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (j : ℕ) < (k : ℕ) + 1), z j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (j : ℕ) < (k : ℕ) + 1), z' j := by
      intro k
      refine Finset.sum_bij (fun j hj => ⟨j.val, by
        have := (Finset.mem_filter.mp hj).2
        omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj
        refine ⟨j.castSucc, ?_, by ext; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j _; rfl
    have hLastFilter :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (j : ℕ) < (Fin.last m : ℕ) + 1), z j =
        ∑ j : Fin (m + 1), z' j := by
      have hEq : Finset.univ.filter (fun j : Fin (m + 2) => (j : ℕ) < m + 1) =
          Finset.univ.image Fin.castSucc := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj; exact ⟨⟨j.val, hj⟩, by ext; rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      change ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (j : ℕ) < m + 1), z j =
        ∑ j : Fin (m + 1), z' j
      rw [hEq, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h)]
    have hSumCon :
        ∑ k : Fin m, (w k.castSucc.castSucc - w k.castSucc.succ) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (j : ℕ) < (k.castSucc : ℕ) + 1), z j =
        ∑ k : Fin m, (w' k.castSucc - w' k.succ) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (j : ℕ) < (k : ℕ) + 1), z' j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fin.val_castSucc]
      rw [hTail k]
      rfl
    have hSumAll : ∑ j : Fin (m + 2), z j = (∑ j : Fin (m + 1), z' j) + z (Fin.last (m + 1)) :=
      Fin.sum_univ_castSucc z
    have hLastSucc : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hSumCon, hLastFilter, hSumAll, hLastSucc]
    change w (Fin.last m).castSucc * (∑ j : Fin (m + 1), z' j) +
      (∑ k : Fin m, (w' k.castSucc - w' k.succ) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (j : ℕ) < (k : ℕ) + 1), z' j) +
      w (Fin.last (m + 1)) * z (Fin.last (m + 1)) =
      w (Fin.last (m + 1)) * ((∑ j : Fin (m + 1), z' j) + z (Fin.last (m + 1))) +
      ((∑ k : Fin m, (w' k.castSucc - w' k.succ) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (j : ℕ) < (k : ℕ) + 1), z' j) +
      (w (Fin.last m).castSucc - w (Fin.last (m + 1))) * (∑ j : Fin (m + 1), z' j))
    ring

lemma lEstimator_le_sum_perm_of_antitone {n : ℕ} {w : Fin n → ℝ} (hw : Antitone w)
    (y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    lEstimator w y ≤ ∑ j : Fin n, w j * y (π j) := by
  cases n with
  | zero => simp [lEstimator]
  | succ m =>
    unfold lEstimator
    rw [abel_sum_fin w (orderStat y), abel_sum_fin w (fun j => y (π j))]
    have hSumEq : ∑ j : Fin (m + 1), orderStat y j = ∑ j : Fin (m + 1), y (π j) := by
      have h1 : ∑ j : Fin (m + 1), orderStat y j = ∑ i : Fin (m + 1), y i :=
        Equiv.sum_comp (Tuple.sort y) y
      have h2 : ∑ j : Fin (m + 1), y (π j) = ∑ i : Fin (m + 1), y i :=
        Equiv.sum_comp π y
      rw [h1, h2]
    rw [hSumEq]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
    have hwdiff : 0 ≤ w k.castSucc - w k.succ := by
      have hle : k.castSucc ≤ k.succ := by
        change (k : ℕ) ≤ (k : ℕ) + 1; omega
      linarith [hw hle]
    exact mul_le_mul_of_nonneg_left
      (sum_filter_orderStat_le_perm ((k : ℕ) + 1) (by omega) y π) hwdiff

/-! ### 4. Axiomatic Properties of L-Estimators and CVaR -/

lemma lEstimator_isYieldAggregator {n : ℕ} {w : Fin n → ℝ} (hw : IsProbSimplex w) :
    IsYieldAggregator (lEstimator w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- IsPosMap
    intro y hy
    have hex : ∃ j : Fin n, 0 < w j := by
      by_contra hno
      push Not at hno
      have h0 : ∑ j : Fin n, w j = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (hno j) (hw.1 j)
      linarith [hw.2]
    rcases hex with ⟨j₀, hj₀⟩
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw.1 j) (orderStat_pos hy j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (orderStat_pos hy j₀)⟩
  · -- IsSymmetric
    intro π y _
    simp [lEstimator, orderStat_comp_perm]
  · -- IsPosHomog
    intro c y hc _
    simp only [lEstimator, orderStat_const_mul hc.le]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  · -- IsMonotoneOnPos
    intro y z _ _ hle
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (orderStat_mono_vec hle j) (hw.1 j)
  · -- IsNormalized
    simp [IsNormalized, lEstimator, orderStat_onesVec, onesVec, hw.2]

lemma isConcaveOnPos_lEstimator_of_antitone {n : ℕ} {w : Fin n → ℝ} (hw : Antitone w) :
    IsConcaveOnPos (lEstimator w) := by
  intro θ u v hθ0 hθ1 _ _
  set z : Fin n → ℝ := fun i => θ * u i + (1 - θ) * v i
  set π : Equiv.Perm (Fin n) := Tuple.sort z
  have hu := lEstimator_le_sum_perm_of_antitone hw u π
  have hv := lEstimator_le_sum_perm_of_antitone hw v π
  have hz : lEstimator w z =
      θ * (∑ j : Fin n, w j * u (π j)) + (1 - θ) * (∑ j : Fin n, w j * v (π j)) := by
    unfold lEstimator
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [orderStat, z, π]
    ring
  rw [hz]
  have h1θ : 0 ≤ 1 - θ := by linarith
  nlinarith

lemma cvarWeights_isProbSimplex {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    IsProbSimplex (cvarWeights n m) := by
  constructor
  · intro j
    unfold cvarWeights
    split_ifs
    · positivity
    · exact le_rfl
  · unfold cvarWeights
    rw [← Finset.sum_filter]
    have hcard : (Finset.univ.filter (fun j : Fin n => (j : ℕ) < m)).card = m := by
      have hEq : Finset.univ.filter (fun j : Fin n => (j : ℕ) < m) =
          Finset.univ.image (fun i : Fin m => (⟨i.val, by omega⟩ : Fin n)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [hEq, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp

lemma cvarWeights_antitone {n m : ℕ} (_hm1 : 1 ≤ m) (_hmn : m ≤ n) :
    Antitone (cvarWeights n m) := by
  intro j₁ j₂ h12
  unfold cvarWeights
  have h12' : (j₁ : ℕ) ≤ (j₂ : ℕ) := h12
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · exact inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) m)
  · exact le_rfl

lemma cvar_eq_lEstimator {n m : ℕ} (_hm1 : 1 ≤ m) (_hmn : m ≤ n) (y : Fin n → ℝ) :
    cvar n m y = lEstimator (cvarWeights n m) y := by
  unfold cvar lEstimator cvarWeights
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma cvar_isConcaveYieldAggregator {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    IsConcaveYieldAggregator (cvar n m) := by
  have hEq : cvar n m = lEstimator (cvarWeights n m) := funext (cvar_eq_lEstimator hm1 hmn)
  rw [hEq]
  exact ⟨lEstimator_isYieldAggregator (cvarWeights_isProbSimplex hm1 hmn),
    isConcaveOnPos_lEstimator_of_antitone (cvarWeights_antitone hm1 hmn)⟩

/-! ### 5. Duality Distortion Helper Lemmas -/

lemma dualityUpper_ge_of_pos {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ} (hy : IsPosVec y) :
    ENNReal.ofReal (ψ y * ψ (invVec y)) ≤ dualityUpper ψ :=
  le_iSup₂ (f := fun (y : Fin n → ℝ) (_ : IsPosVec y) => ENNReal.ofReal (ψ y * ψ (invVec y))) y hy

lemma dualityLower_ge_of_pos {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} (_hpos : IsPosMap ψ)
    {y : Fin n → ℝ} (hy : IsPosVec y) :
    ENNReal.ofReal ((ψ y * ψ (invVec y))⁻¹) ≤ dualityLower ψ :=
  le_iSup₂ (f := fun (y : Fin n → ℝ) (_ : IsPosVec y) => ENNReal.ofReal ((ψ y * ψ (invVec y))⁻¹)) y hy

lemma dualityUpper_eq_top_of_unbounded {n : ℕ} {ψ : (Fin n → ℝ) → ℝ}
    (h : ∀ B : ℝ, ∃ y : Fin n → ℝ, IsPosVec y ∧ B ≤ ψ y * ψ (invVec y)) :
    dualityUpper ψ = ⊤ := by
  rw [eq_top_iff]
  by_contra hlt
  push Not at hlt
  have hfin : dualityUpper ψ ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨y, hy, hBy⟩ := h ((dualityUpper ψ).toReal + 1)
  have h1 : ENNReal.ofReal ((dualityUpper ψ).toReal + 1) ≤ dualityUpper ψ :=
    le_trans (ENNReal.ofReal_le_ofReal hBy) (dualityUpper_ge_of_pos hy)
  have h2 : (dualityUpper ψ).toReal + 1 ≤ (dualityUpper ψ).toReal := by
    have := ENNReal.toReal_mono hfin h1
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  linarith

lemma dualityLower_eq_top_of_inf_zero {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} (hpos : IsPosMap ψ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y : Fin n → ℝ, IsPosVec y ∧ ψ y * ψ (invVec y) ≤ ε) :
    dualityLower ψ = ⊤ := by
  rw [eq_top_iff]
  by_contra hlt
  push Not at hlt
  have hfin : dualityLower ψ ≠ ⊤ := ne_top_of_lt hlt
  have hB : 0 < (dualityLower ψ).toReal + 1 := by positivity
  obtain ⟨y, hy, hyle⟩ := h (((dualityLower ψ).toReal + 1)⁻¹) (inv_pos.mpr hB)
  have hprodPos : 0 < ψ y * ψ (invVec y) := mul_pos (hpos y hy) (hpos (invVec y) (isPosVec_invVec hy))
  have hinv : (dualityLower ψ).toReal + 1 ≤ (ψ y * ψ (invVec y))⁻¹ := by
    rw [← inv_inv ((dualityLower ψ).toReal + 1)]
    exact inv_anti₀ hprodPos hyle
  have h1 : ENNReal.ofReal ((dualityLower ψ).toReal + 1) ≤ dualityLower ψ :=
    le_trans (ENNReal.ofReal_le_ofReal hinv) (dualityLower_ge_of_pos hpos hy)
  have h2 : (dualityLower ψ).toReal + 1 ≤ (dualityLower ψ).toReal := by
    have := ENNReal.toReal_mono hfin h1
    rwa [ENNReal.toReal_ofReal hB.le] at this
  linarith

lemma dualityUpper_eq_one_of_le_one {n : ℕ} {ψ : (Fin n → ℝ) → ℝ}
    (hN : IsNormalized ψ) (hle : ∀ y : Fin n → ℝ, IsPosVec y → ψ y * ψ (invVec y) ≤ 1) :
    dualityUpper ψ = 1 := by
  apply le_antisymm
  · refine iSup₂_le fun y hy => ?_
    simpa using ENNReal.ofReal_le_ofReal (hle y hy)
  · have h1 := dualityUpper_ge_of_pos (ψ := ψ) (isPosVec_onesVec n)
    unfold IsNormalized at hN
    simpa [invVec_onesVec, hN] using h1

lemma dualDistortion_eq_one_of_selfDual {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} (hpos : IsPosMap ψ)
    (h : ∀ y : Fin n → ℝ, IsPosVec y → ψ y * ψ (invVec y) = 1) :
    dualDistortion ψ = 1 := by
  have hU : dualityUpper ψ = 1 := by
    apply le_antisymm
    · refine iSup₂_le fun y hy => by simp [h y hy]
    · have h1 := dualityUpper_ge_of_pos (ψ := ψ) (isPosVec_onesVec n)
      simpa [h (onesVec n) (isPosVec_onesVec n)] using h1
  have hL : dualityLower ψ = 1 := by
    apply le_antisymm
    · refine iSup₂_le fun y hy => by simp [h y hy]
    · have h1 := dualityLower_ge_of_pos (ψ := ψ) hpos (isPosVec_onesVec n)
      simpa [h (onesVec n) (isPosVec_onesVec n)] using h1
  simp [dualDistortion, hU, hL]

lemma survivalFactor_nonneg {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} (hpos : IsPosMap ψ)
    {k : ℕ} (hkn : k ≤ n) :
    0 ≤ survivalFactor ψ k := by
  unfold survivalFactor
  apply Real.sInf_nonneg
  rintro r ⟨ε, hε, rfl⟩
  exact (hpos _ (isPosVec_dropVec hkn hε)).le

lemma survivalFactor_le_of_pos {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} (hpos : IsPosMap ψ)
    {k : ℕ} (hkn : k ≤ n) {ε : ℝ} (hε : 0 < ε) :
    survivalFactor ψ k ≤ ψ (dropVec n k ε) := by
  unfold survivalFactor
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨δ, hδ, rfl⟩
    exact (hpos _ (isPosVec_dropVec hkn hδ)).le
  · exact ⟨ε, hε, rfl⟩

lemma survivalFactor_eq_of_tendsto_ge {n : ℕ} {ψ : (Fin n → ℝ) → ℝ}
    {k : ℕ} (_hkn : k ≤ n) (c : ℝ)
    (hge : ∀ ε : ℝ, 0 < ε → c ≤ ψ (dropVec n k ε))
    (hlim : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ψ (dropVec n k ε) < c + δ) :
    survivalFactor ψ k = c := by
  unfold survivalFactor
  have hne : {r : ℝ | ∃ ε : ℝ, 0 < ε ∧ r = ψ (dropVec n k ε)}.Nonempty :=
    ⟨ψ (dropVec n k 1), 1, zero_lt_one, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ ε : ℝ, 0 < ε ∧ r = ψ (dropVec n k ε)} :=
    ⟨c, by rintro r ⟨ε, hε, rfl⟩; exact hge ε hε⟩
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    obtain ⟨ε, hε, hlt⟩ := hlim (sInf {r : ℝ | ∃ ε : ℝ, 0 < ε ∧ r = ψ (dropVec n k ε)} - c) (by linarith)
    have hle := csInf_le hbdd ⟨ε, hε, rfl⟩
    linarith
  · exact le_csInf hne (by rintro r ⟨ε, hε, rfl⟩; exact hge ε hε)

end DualityConcavityMultipleAggregators
