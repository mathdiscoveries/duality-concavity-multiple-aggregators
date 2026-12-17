/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DualityConcavityMultipleAggregators.BalancedMean
public import DualityConcavityMultipleAggregators.GeomCVaR
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Elementary Symmetric Quotients, Parallel-Sum Recurrence, and Central Aggregator `Q_n^*` (`DualityConcavityMultipleAggregators.ElemSymQuotients`)

Pure-kernel proofs of:
- Classical Background Lemma 13 (`parallelSum_recurrence_and_marcusLopes_superadditivity`),
  explicitly crediting Marcus & Lopes (1957), McLeod (1959), Bullen & Marcus (1961), Ando (1983),
  Anderson-Morley-Trapp (1984), and Sra (2018/2020).
- Theorem 14 (`centralElemSymQuotient_properties_and_gap`): closed-form concave self-duality,
  exact survival curves, and exact algebraic gaps between `B_n` and `Q_n^*`.
- Theorem 12 (`half_sample_breakdown_impossibility`): half-sample breakdown impossibility plus
  exact `√u` sharpness witnesses `B_{2r}` and `Q_{2r}^*`.
- Supporting Definition 3 / Remark 6 scale bound (`survivalFactor_scale_bound`) and heterogeneous-survivor
  inflation counterexample (`def3_heterogeneous_survivor_counterexample`).
-/

@[expose] public section

namespace DualityConcavityMultipleAggregators

open scoped ENNReal

/-! ### 1. Basic Algebraic Identities for `elemSym` -/

lemma elemSym_zero {n : ℕ} (y : Fin n → ℝ) : elemSym 0 y = 1 := by
  simp [elemSym]

lemma elemSym_one {n : ℕ} (y : Fin n → ℝ) : elemSym 1 y = ∑ i : Fin n, y i := by
  unfold elemSym
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp

lemma elemSym_of_gt {n k : ℕ} (h : n < k) (y : Fin n → ℝ) : elemSym k y = 0 := by
  unfold elemSym
  have hEmpty : ((Finset.univ : Finset (Fin n)).powersetCard k) = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simpa using h
  simp [hEmpty]

lemma elemSym_onesVec (n k : ℕ) : elemSym k (onesVec n) = (n.choose k : ℝ) := by
  simp [elemSym, onesVec]

lemma elemSym_nonneg {n : ℕ} (k : ℕ) {y : Fin n → ℝ} (hy : IsNonnegVec y) :
    0 ≤ elemSym k y := by
  unfold elemSym
  exact Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun i _ => hy i

lemma elemSym_pos {n k : ℕ} (hkn : k ≤ n) {y : Fin n → ℝ} (hy : IsPosVec y) :
    0 < elemSym k y := by
  unfold elemSym
  have hne : ((Finset.univ : Finset (Fin n)).powersetCard k).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hkn
  exact Finset.sum_pos (fun S _ => Finset.prod_pos fun i _ => hy i) hne

lemma elemSym_comp_perm {n : ℕ} (k : ℕ) (y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    elemSym k (y ∘ π) = elemSym k y := by
  unfold elemSym
  refine Finset.sum_bij (fun S _ => S.image π) ?_ ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_powersetCard.mp hS with ⟨_, hCard⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_image_of_injective S π.injective, hCard]⟩
  · intro S₁ _ S₂ _ hEq
    ext i
    have h := Finset.ext_iff.mp hEq (π i)
    simpa [Finset.mem_image, π.injective.eq_iff] using h
  · intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨_, hCard⟩
    refine ⟨T.image π.symm, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_image_of_injective T π.symm.injective, hCard]⟩
    · ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
      · intro hx; exact ⟨π.symm x, ⟨x, hx, rfl⟩, π.apply_symm_apply x⟩
  · intro S _
    rw [Finset.prod_image (fun a _ b _ h => π.injective h)]
    rfl

lemma elemSym_const_mul {n : ℕ} (k : ℕ) (c : ℝ) (y : Fin n → ℝ) :
    elemSym k (fun i => c * y i) = c ^ k * elemSym k y := by
  unfold elemSym
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hCard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  rw [Finset.prod_mul_distrib, Finset.prod_const, hCard]

lemma elemSym_invVec {n k : ℕ} (hkn : k ≤ n) {y : Fin n → ℝ} (hy : IsPosVec y) :
    elemSym k (invVec y) = elemSym (n - k) y / (∏ i : Fin n, y i) := by
  have hProdPos : 0 < ∏ i : Fin n, y i := Finset.prod_pos fun i _ => hy i
  rw [eq_div_iff hProdPos.ne']
  unfold elemSym
  rw [Finset.sum_mul]
  refine Finset.sum_bij (fun S _ => Finset.univ \ S) ?_ ?_ ?_ ?_
  · intro S hS
    have hCard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hCard]
  · intro S₁ _ S₂ _ hEq
    ext i
    have h := Finset.ext_iff.mp hEq i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h
    exact not_iff_not.mp h
  · intro T hT
    have hCard : T.card = n - k := (Finset.mem_powersetCard.mp hT).2
    refine ⟨Finset.univ \ T, ?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hCard]
      omega
    · ext i; simp
  · intro S _
    have hProdSplit : (∏ i : Fin n, y i) = (∏ i ∈ S, y i) * (∏ i ∈ Finset.univ \ S, y i) := by
      have hDisj : Disjoint S (Finset.univ \ S) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
      rw [← Finset.prod_union hDisj, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    have hProdInv : (∏ i ∈ S, invVec y i) * (∏ i ∈ S, y i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      exact inv_mul_cancel₀ (hy i).ne'
    rw [hProdSplit, ← mul_assoc, hProdInv, one_mul]

/-- Pascal / coordinate-deletion decomposition of `e_{k + 1}(y)` along coordinate `i`. -/
lemma elemSym_split_coord {m : ℕ} (k : ℕ) (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    elemSym (k + 1) y = elemSym (k + 1) (deleteCoord y i) + y i * elemSym k (deleteCoord y i) := by
  unfold elemSym
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (Fin (m + 1))).powersetCard (k + 1))
    (fun S => i ∉ S)]
  congr 1
  · -- Subsets not containing i biject with powersetCard (k + 1) of Fin m via image i.succAbove
    refine (Finset.sum_bij (fun T _ => T.image i.succAbove) ?_ ?_ ?_ ?_).symm
    · intro T hT
      have hCard : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective T (Fin.succAbove_right_injective), hCard]
      · simp only [Finset.mem_image, not_exists, not_and]
        intro x _ hx
        exact Fin.succAbove_ne i x hx
    · intro T₁ _ T₂ _ hEq
      ext x
      have h := Finset.ext_iff.mp hEq (i.succAbove x)
      simpa [Finset.mem_image, (Fin.succAbove_right_injective (p := i)).eq_iff] using h
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hiNotS⟩
      have hCard : S.card = k + 1 := (Finset.mem_powersetCard.mp hSp).2
      let T : Finset (Fin m) := Finset.univ.filter (fun x => i.succAbove x ∈ S)
      have hImg : T.image i.succAbove = S := by
        ext j
        simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hj
          have hne : j ≠ i := fun h => hiNotS (h ▸ hj)
          obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨x, hj, rfl⟩
      refine ⟨T, ?_, hImg⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      have := Finset.card_image_of_injective T (Fin.succAbove_right_injective (p := i))
      rw [hImg, hCard] at this
      exact this.symm
    · intro T _
      rw [Finset.prod_image (fun a _ b _ h => Fin.succAbove_right_injective h)]
      rfl
  · -- Subsets containing i biject with powersetCard k of Fin m via insert i (T.image i.succAbove)
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun T _ => insert i (T.image i.succAbove)) ?_ ?_ ?_ ?_).symm
    · intro T hT
      have hCard : T.card = k := (Finset.mem_powersetCard.mp hT).2
      have hiNotImg : i ∉ T.image i.succAbove := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro x _ hx; exact Fin.succAbove_ne i x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hiNotImg,
          Finset.card_image_of_injective T Fin.succAbove_right_injective, hCard]
      · simp
    · intro T₁ _ T₂ _ hEq
      ext x
      have h := Finset.ext_iff.mp hEq (i.succAbove x)
      have hne : i.succAbove x ≠ i := Fin.succAbove_ne i x
      simpa [Finset.mem_insert, hne, Finset.mem_image,
        (Fin.succAbove_right_injective (p := i)).eq_iff] using h
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hiS⟩
      have hiMem : i ∈ S := not_not.mp hiS
      have hCard : S.card = k + 1 := (Finset.mem_powersetCard.mp hSp).2
      let T : Finset (Fin m) := Finset.univ.filter (fun x => i.succAbove x ∈ S)
      have hImg : insert i (T.image i.succAbove) = S := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (rfl | ⟨x, hx, rfl⟩)
          · exact hiMem
          · exact hx
        · intro hj
          by_cases hji : j = i
          · exact Or.inl hji
          · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hji
            exact Or.inr ⟨x, hj, rfl⟩
      refine ⟨T, ?_, hImg⟩
      have hiNotImg : i ∉ T.image i.succAbove := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro x _ hx; exact Fin.succAbove_ne i x hx
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      have h1 : (insert i (T.image i.succAbove)).card = T.card + 1 := by
        rw [Finset.card_insert_of_notMem hiNotImg,
          Finset.card_image_of_injective T Fin.succAbove_right_injective]
      rw [hImg, hCard] at h1
      omega
    · intro T _
      have hiNotImg : i ∉ T.image i.succAbove := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro x _ hx; exact Fin.succAbove_ne i x hx
      rw [Finset.prod_insert hiNotImg,
        Finset.prod_image (fun a _ b _ h => Fin.succAbove_right_injective h)]
      rfl

lemma sum_mul_elemSym_deleteCoord {m : ℕ} (k : ℕ) (y : Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 1), y i * elemSym k (deleteCoord y i) =
      ((k + 1 : ℕ) : ℝ) * elemSym (k + 1) y := by
  -- For each i, y i * elemSym k (deleteCoord y i) = ∑ S ∈ powersetCard (k+1) with i ∈ S, ∏ j ∈ S, y j
  have hEach : ∀ i : Fin (m + 1), y i * elemSym k (deleteCoord y i) =
      ∑ S ∈ ((Finset.univ : Finset (Fin (m + 1))).powersetCard (k + 1)).filter (fun S => i ∈ S),
        ∏ j ∈ S, y j := by
    intro i
    have hSplit := elemSym_split_coord k y i
    unfold elemSym at hSplit ⊢
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Fin (m + 1))).powersetCard (k + 1)) (fun S => i ∉ S)] at hSplit
    have hEq1 : ∑ S ∈ ((Finset.univ : Finset (Fin (m + 1))).powersetCard (k + 1)).filter
        (fun S => i ∉ S), ∏ j ∈ S, y j =
        ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1), ∏ j ∈ T, deleteCoord y i j := by
      refine (Finset.sum_bij (fun T _ => T.image i.succAbove) ?_ ?_ ?_ ?_).symm
      · intro T hT
        have hCard : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective T Fin.succAbove_right_injective, hCard]
        · simp only [Finset.mem_image, not_exists, not_and]
          intro x _ hx; exact Fin.succAbove_ne i x hx
      · intro T₁ _ T₂ _ hEq
        ext x
        have h := Finset.ext_iff.mp hEq (i.succAbove x)
        simpa [Finset.mem_image, (Fin.succAbove_right_injective (p := i)).eq_iff] using h
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSp, hiNotS⟩
        have hCard : S.card = k + 1 := (Finset.mem_powersetCard.mp hSp).2
        let T : Finset (Fin m) := Finset.univ.filter (fun x => i.succAbove x ∈ S)
        have hImg : T.image i.succAbove = S := by
          ext j
          simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hj
            have hne : j ≠ i := fun h => hiNotS (h ▸ hj)
            obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨x, hj, rfl⟩
        refine ⟨T, ?_, hImg⟩
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        have := Finset.card_image_of_injective T (Fin.succAbove_right_injective (p := i))
        rw [hImg, hCard] at this
        exact this.symm
      · intro T _
        rw [Finset.prod_image (fun a _ b _ h => Fin.succAbove_right_injective h)]
        rfl
    have hFilterEq :
        ((Finset.univ : Finset (Fin (m + 1))).powersetCard (k + 1)).filter (fun S => ¬ i ∉ S) =
        ((Finset.univ : Finset (Fin (m + 1))).powersetCard (k + 1)).filter (fun S => i ∈ S) := by
      ext S; simp
    rw [hEq1, hFilterEq] at hSplit
    linarith
  rw [Finset.sum_congr rfl fun i _ => hEach i]
  -- Swap sums over i and S
  calc ∑ i : Fin (m + 1),
        ∑ S ∈ ((Finset.univ : Finset (Fin (m + 1))).powersetCard (k + 1)).filter (fun S => i ∈ S),
          ∏ j ∈ S, y j
      = ∑ i : Fin (m + 1),
          ∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard (k + 1),
            if i ∈ S then ∏ j ∈ S, y j else 0 := by
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    _ = ∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard (k + 1),
          ∑ i : Fin (m + 1), if i ∈ S then ∏ j ∈ S, y j else 0 := Finset.sum_comm
    _ = ∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard (k + 1),
          ((k + 1 : ℕ) : ℝ) * ∏ j ∈ S, y j := by
        refine Finset.sum_congr rfl fun S hS => ?_
        have hCard : S.card = k + 1 := (Finset.mem_powersetCard.mp hS).2
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, hCard, nsmul_eq_mul]
    _ = ((k + 1 : ℕ) : ℝ) * elemSym (k + 1) y := by
        unfold elemSym; rw [Finset.mul_sum]

/-! ### 2. Classical Background Lemma 13: Parallel-Sum Recurrence & Marcus-Lopes Superadditivity -/

lemma parallelSum_superadditive_id {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    parallelSum (a + c) (b + d) - (parallelSum a b + parallelSum c d) =
      (a * d - b * c) ^ 2 / ((a + b) * (c + d) * (a + b + c + d)) ∧
    0 ≤ parallelSum (a + c) (b + d) - (parallelSum a b + parallelSum c d) := by
  have hEq : parallelSum (a + c) (b + d) - (parallelSum a b + parallelSum c d) =
      (a * d - b * c) ^ 2 / ((a + b) * (c + d) * (a + b + c + d)) := by
    unfold parallelSum
    have h1 : a + b ≠ 0 := by linarith
    have h2 : c + d ≠ 0 := by linarith
    have h3 : a + c + (b + d) ≠ 0 := by linarith
    have h4 : a + b + c + d ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨hEq, ?_⟩
  rw [hEq]
  positivity

lemma parallelSum_strictMono {a b a' b' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (hla : a ≤ a') (hlb : b ≤ b') (hstrict : a < a' ∨ b < b') :
    parallelSum a b < parallelSum a' b' := by
  unfold parallelSum
  have hDiff : a' * b' / (a' + b') - a * b / (a + b) =
      (a' * a * (b' - b) + b' * b * (a' - a)) / ((a' + b') * (a + b)) := by
    have h1 : a' + b' ≠ 0 := by linarith
    have h2 : a + b ≠ 0 := by linarith
    field_simp; ring
  have hPos : 0 < a' * a * (b' - b) + b' * b * (a' - a) := by
    rcases hstrict with hlt | hlt
    · have h1 : 0 ≤ a' * a * (b' - b) := mul_nonneg (mul_nonneg ha'.le ha.le) (by linarith)
      have h2 : 0 < b' * b * (a' - a) := mul_pos (mul_pos hb' hb) (by linarith)
      linarith
    · have h1 : 0 < a' * a * (b' - b) := mul_pos (mul_pos ha' ha) (by linarith)
      have h2 : 0 ≤ b' * b * (a' - a) := mul_nonneg (mul_nonneg hb'.le hb.le) (by linarith)
      linarith
  have hDen : 0 < (a' + b') * (a + b) := by positivity
  linarith [div_pos hPos hDen]

lemma parallelSum_mono {a b a' b' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (hla : a ≤ a') (hlb : b ≤ b') :
    parallelSum a b ≤ parallelSum a' b' := by
  rcases eq_or_lt_of_le hla with rfl | hlt
  · rcases eq_or_lt_of_le hlb with rfl | hlt'
    · exact le_rfl
    · exact (parallelSum_strictMono ha hb ha' hb' le_rfl hlb (Or.inr hlt')).le
  · exact (parallelSum_strictMono ha hb ha' hb' hla hlb (Or.inl hlt)).le

lemma elemSymQuot_parallel_recurrence {m k : ℕ} (_hm : 1 ≤ m) (hk2 : 2 ≤ k) (hkn : k ≤ m + 1)
    {y : Fin (m + 1) → ℝ} (hy : IsPosVec y) :
    elemSymQuot (m + 1) k y =
      (k : ℝ)⁻¹ * ∑ i : Fin (m + 1), parallelSum (y i) (elemSymQuot m (k - 1) (deleteCoord y i)) := by
  have hTerm : ∀ i : Fin (m + 1),
      parallelSum (y i) (elemSymQuot m (k - 1) (deleteCoord y i)) =
      y i * elemSym (k - 1) (deleteCoord y i) / elemSym (k - 1) y := by
    intro i
    have hDelPos : IsPosVec (deleteCoord y i) := fun j => hy (i.succAbove j)
    have hApos : 0 < elemSym (k - 1) (deleteCoord y i) := elemSym_pos (by omega) hDelPos
    have hBpos : 0 < elemSym (k - 2) (deleteCoord y i) := elemSym_pos (by omega) hDelPos
    have hSplit : elemSym (k - 1) y =
        elemSym (k - 1) (deleteCoord y i) + y i * elemSym (k - 2) (deleteCoord y i) := by
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      conv_lhs => rw [hk1]
      rw [elemSym_split_coord (k - 2) y i, ← hk1]
    have hDenPos : 0 < elemSym (k - 1) y := elemSym_pos (by omega) hy
    unfold parallelSum elemSymQuot
    have hksub : k - 1 - 1 = k - 2 := by omega
    rw [hksub]
    have hSumNe : y i + elemSym (k - 1) (deleteCoord y i) / elemSym (k - 2) (deleteCoord y i) ≠ 0 := by
      have hyi := hy i
      positivity
    rw [hSplit]
    field_simp [hBpos.ne', hSumNe]
    ring
  rw [Finset.sum_congr rfl fun i _ => hTerm i]
  have hSumDiv : ∑ i : Fin (m + 1), y i * elemSym (k - 1) (deleteCoord y i) / elemSym (k - 1) y =
      (∑ i : Fin (m + 1), y i * elemSym (k - 1) (deleteCoord y i)) / elemSym (k - 1) y := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hSumDiv]
  have hSum : ∑ i : Fin (m + 1), y i * elemSym (k - 1) (deleteCoord y i) =
      (k : ℝ) * elemSym k y := by
    have hk1 : (k - 1) + 1 = k := by omega
    have h := sum_mul_elemSym_deleteCoord (k - 1) y
    rwa [hk1] at h
  rw [hSum]
  unfold elemSymQuot
  have hkNe : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

lemma elemSymQuot_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {y : Fin n → ℝ} (hy : IsPosVec y) :
    0 < elemSymQuot n k y :=
  div_pos (elemSym_pos hkn hy) (elemSym_pos (by omega) hy)

lemma elemSymQuot_isPosHomog {n k : ℕ} (hk1 : 1 ≤ k) (_hkn : k ≤ n) :
    IsPosHomog (elemSymQuot n k) := by
  intro c y hc _
  unfold elemSymQuot
  rw [elemSym_const_mul, elemSym_const_mul]
  have hk : k = (k - 1) + 1 := by omega
  have hcPow : c ^ k = c * c ^ (k - 1) := by conv_lhs => rw [hk]; rw [pow_succ']
  rw [hcPow]
  have h1 : c * c ^ (k - 1) * elemSym k y / (c ^ (k - 1) * elemSym (k - 1) y) =
      c ^ (k - 1) * (c * elemSym k y) / (c ^ (k - 1) * elemSym (k - 1) y) := by ring
  rw [h1, mul_div_mul_left _ _ (pow_ne_zero (k - 1) hc.ne'), mul_div_assoc]

lemma elemSymQuot_marcusLopes_ind :
    ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, k ≤ n →
      IsSuperadditiveOnPos (elemSymQuot n k) ∧
      IsStrictMonoCoordOnPos (elemSymQuot n k) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ n hkn
    cases k with
    | zero =>
      -- k + 1 = 1: f_{n, 1}(y) = ∑ i, y i
      have hEq : ∀ y : Fin n → ℝ, elemSymQuot n 1 y = ∑ i : Fin n, y i := fun y => by
        simp [elemSymQuot, elemSym_one, elemSym_zero]
      constructor
      · intro u v _ _
        simp only [hEq, Finset.sum_add_distrib, le_refl]
      · intro y z _ _ hle ⟨i₀, hi₀⟩
        simp only [hEq]
        exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    | succ k' =>
      -- k' + 2 ≥ 2, so n ≥ 2; write n = m + 1 with m ≥ 1
      cases n with
      | zero => omega
      | succ m =>
        have hm : 1 ≤ m := by omega
        have hIH := ih (by omega) m (by omega)
        constructor
        · -- Superadditivity
          intro u v hu hv
          rw [elemSymQuot_parallel_recurrence hm (by omega) hkn (isPosVec_add hu hv),
            elemSymQuot_parallel_recurrence hm (by omega) hkn hu,
            elemSymQuot_parallel_recurrence hm (by omega) hkn hv]
          rw [← mul_add, ← Finset.sum_add_distrib]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun i _ => ?_
          have hdu : IsPosVec (deleteCoord u i) := fun j => hu (i.succAbove j)
          have hdv : IsPosVec (deleteCoord v i) := fun j => hv (i.succAbove j)
          have hDelAdd : deleteCoord (fun j => u j + v j) i =
              fun j => deleteCoord u i j + deleteCoord v i j := rfl
          have hIHuv := hIH.1 (deleteCoord u i) (deleteCoord v i) hdu hdv
          have hfuPos : 0 < elemSymQuot m (k' + 1) (deleteCoord u i) :=
            elemSymQuot_pos (by omega) (by omega) hdu
          have hfvPos : 0 < elemSymQuot m (k' + 1) (deleteCoord v i) :=
            elemSymQuot_pos (by omega) (by omega) hdv
          have hfuvPos : 0 < elemSymQuot m (k' + 1) (deleteCoord (fun j => u j + v j) i) :=
            elemSymQuot_pos (by omega) (by omega) (isPosVec_add hdu hdv)
          have hStep1 := (parallelSum_superadditive_id (hu i) hfuPos (hv i) hfvPos).2
          have hStep2 := parallelSum_mono (add_pos (hu i) (hv i)) (add_pos hfuPos hfvPos)
            (add_pos (hu i) (hv i)) hfuvPos le_rfl (by simpa [hDelAdd] using hIHuv)
          have hSub : k' + 2 - 1 = k' + 1 := by omega
          rw [hSub]
          linarith
        · -- Strict coordinatewise monotonicity
          intro y z hy hz hle ⟨i₀, hi₀⟩
          rw [elemSymQuot_parallel_recurrence hm (by omega) hkn hy,
            elemSymQuot_parallel_recurrence hm (by omega) hkn hz]
          apply mul_lt_mul_of_pos_left _ (by positivity)
          have hSub : k' + 2 - 1 = k' + 1 := by omega
          rw [hSub]
          have hMonoDel : ∀ i : Fin (m + 1),
              elemSymQuot m (k' + 1) (deleteCoord y i) ≤ elemSymQuot m (k' + 1) (deleteCoord z i) := by
            intro i
            have hdy : IsPosVec (deleteCoord y i) := fun j => hy (i.succAbove j)
            have hdz : IsPosVec (deleteCoord z i) := fun j => hz (i.succAbove j)
            by_cases heq : deleteCoord y i = deleteCoord z i
            · rw [heq]
            · have hex : ∃ j, deleteCoord y i j < deleteCoord z i j := by
                by_contra hno; push Not at hno
                exact heq (funext fun j => le_antisymm (hle (i.succAbove j)) (hno j))
              exact (hIH.2 _ _ hdy hdz (fun j => hle (i.succAbove j)) hex).le
          refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
          · intro i _
            have hdy : IsPosVec (deleteCoord y i) := fun j => hy (i.succAbove j)
            have hdz : IsPosVec (deleteCoord z i) := fun j => hz (i.succAbove j)
            exact parallelSum_mono (hy i) (elemSymQuot_pos (by omega) (by omega) hdy)
              (hz i) (elemSymQuot_pos (by omega) (by omega) hdz) (hle i) (hMonoDel i)
          · have hdy : IsPosVec (deleteCoord y i₀) := fun j => hy (i₀.succAbove j)
            have hdz : IsPosVec (deleteCoord z i₀) := fun j => hz (i₀.succAbove j)
            exact parallelSum_strictMono (hy i₀) (elemSymQuot_pos (by omega) (by omega) hdy)
              (hz i₀) (elemSymQuot_pos (by omega) (by omega) hdz) (hle i₀) (hMonoDel i₀)
              (Or.inl hi₀)

/-- Classical Background Lemma 13 (`parallelSum_recurrence_and_marcusLopes_superadditivity`, Parallel-Sum Recurrence and Marcus-Lopes Superadditivity). -/
theorem parallelSum_recurrence_and_marcusLopes_superadditivity :
    (∀ (m k : ℕ), 1 ≤ m → 2 ≤ k → k ≤ m + 1 →
      ∀ y : Fin (m + 1) → ℝ, IsPosVec y →
        elemSymQuot (m + 1) k y =
          (k : ℝ)⁻¹ * ∑ i : Fin (m + 1), parallelSum (y i) (elemSymQuot m (k - 1) (deleteCoord y i))) ∧
    (∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
      parallelSum (a + c) (b + d) - (parallelSum a b + parallelSum c d) =
        (a * d - b * c) ^ 2 / ((a + b) * (c + d) * (a + b + c + d)) ∧
      0 ≤ parallelSum (a + c) (b + d) - (parallelSum a b + parallelSum c d)) ∧
    (∀ a b a' b' : ℝ, 0 < a → 0 < b → 0 < a' → 0 < b' → a ≤ a' → b ≤ b' → (a < a' ∨ b < b') →
      parallelSum a b < parallelSum a' b') ∧
    (∀ (n k : ℕ), 1 ≤ n → 1 ≤ k → k ≤ n →
      IsSuperadditiveOnPos (elemSymQuot n k) ∧
      IsConcaveOnPos (elemSymQuot n k) ∧
      IsStrictMonoCoordOnPos (elemSymQuot n k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m k hm hk2 hkn y hy
    exact elemSymQuot_parallel_recurrence hm hk2 hkn hy
  · intro a b c d ha hb hc hd
    exact parallelSum_superadditive_id ha hb hc hd
  · intro a b a' b' ha hb ha' hb' hla hlb hstrict
    exact parallelSum_strictMono ha hb ha' hb' hla hlb hstrict
  · intro n k _ hk1 hkn
    have hML := elemSymQuot_marcusLopes_ind k hk1 n hkn
    exact ⟨hML.1, isConcaveOnPos_of_superadditive_homog (elemSymQuot_isPosHomog hk1 hkn) hML.1, hML.2⟩

/-! ### 3. `elemSym` Bounds on `dropVec` and Theorem 14 (`Q_n^*`) -/

lemma elemSym_dropVec_bounds {n k j : ℕ} (hkn : k ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (((n - k).choose j : ℕ) : ℝ) ≤ elemSym j (dropVec n k ε) ∧
    elemSym j (dropVec n k ε) ≤ (((n - k).choose j : ℕ) : ℝ) + ((n.choose j : ℕ) : ℝ) * ε := by
  set I₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) < n - k)
  have hCardI₀ : I₀.card = n - k := by
    have hEq : I₀ = Finset.univ.image (fun i : Fin (n - k) => (⟨i.val, by omega⟩ : Fin n)) := by
      ext x
      simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [hEq, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
  unfold elemSym
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (Fin n)).powersetCard j)
    (fun S => S ⊆ I₀)]
  have hGoodEq : ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun S => S ⊆ I₀),
      ∏ i ∈ S, dropVec n k ε i = (((n - k).choose j : ℕ) : ℝ) := by
    have hFiltEq : ((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun S => S ⊆ I₀) =
        I₀.powersetCard j := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact and_comm
    rw [hFiltEq]
    have hTerm : ∀ S ∈ I₀.powersetCard j, ∏ i ∈ S, dropVec n k ε i = 1 := by
      intro S hS
      refine Finset.prod_eq_one fun i hi => ?_
      have hSub := (Finset.mem_powersetCard.mp hS).1
      have hilt : (i : ℕ) < n - k := (Finset.mem_filter.mp (hSub hi)).2
      simp [dropVec, hilt]
    rw [Finset.sum_congr rfl hTerm, Finset.sum_const, Finset.card_powersetCard, hCardI₀,
      nsmul_eq_mul, mul_one]
  rw [hGoodEq]
  constructor
  · have hNonneg : 0 ≤ ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter
        (fun S => ¬ S ⊆ I₀), ∏ i ∈ S, dropVec n k ε i :=
      Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun i _ => (isPosVec_dropVec hkn hε0 i).le
    linarith
  · have hBadLe : ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter
        (fun S => ¬ S ⊆ I₀), ∏ i ∈ S, dropVec n k ε i ≤ ((n.choose j : ℕ) : ℝ) * ε := by
      have hTermLe : ∀ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter
          (fun S => ¬ S ⊆ I₀), ∏ i ∈ S, dropVec n k ε i ≤ ε := by
        intro S hS
        have hNotSub : ¬ S ⊆ I₀ := (Finset.mem_filter.mp hS).2
        rw [Finset.not_subset] at hNotSub
        obtain ⟨i₀, hi₀S, hi₀NotI⟩ := hNotSub
        have hGe : ¬ ((i₀ : ℕ) < n - k) := by
          intro h; exact hi₀NotI (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, h⟩)
        rw [← Finset.mul_prod_erase S _ hi₀S]
        have hVal : dropVec n k ε i₀ = ε := by simp [dropVec, hGe]
        rw [hVal]
        have hRestLe1 : ∏ i ∈ S.erase i₀, dropVec n k ε i ≤ 1 := by
          have hAll : ∀ T : Finset (Fin n), ∏ i ∈ T, dropVec n k ε i ≤ 1 := by
            intro T
            induction T using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              have h1 : dropVec n k ε a ≤ 1 := by unfold dropVec; split_ifs; exact le_rfl; exact hε1
              have h2 : 0 ≤ ∏ i ∈ s, dropVec n k ε i :=
                Finset.prod_nonneg fun i _ => (isPosVec_dropVec hkn hε0 i).le
              nlinarith
          exact hAll (S.erase i₀)
        nlinarith
      calc ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun S => ¬ S ⊆ I₀),
              ∏ i ∈ S, dropVec n k ε i
          ≤ ∑ _S ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun S => ¬ S ⊆ I₀), ε :=
            Finset.sum_le_sum hTermLe
        _ = ((((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun S => ¬ S ⊆ I₀)).card : ℝ) * ε := by
            simp
        _ ≤ (((Finset.univ : Finset (Fin n)).powersetCard j).card : ℝ) * ε := by
            apply mul_le_mul_of_nonneg_right _ hε0.le
            exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
        _ = ((n.choose j : ℕ) : ℝ) * ε := by simp
    linarith

lemma elemSym_dropVec_vanish_ratio {n k a b : ℕ} (hkn : k ≤ n) (hba : b < a) (han : a ≤ n)
    (hp : n - k < a) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    elemSym a (dropVec n k ε) / elemSym b (dropVec n k ε) ≤ ((n.choose a : ℕ) : ℝ) * ε := by
  set p : ℕ := n - k
  have hNumLe : elemSym a (dropVec n k ε) ≤ ((n.choose a : ℕ) : ℝ) * ε ^ (a - p) := by
    unfold elemSym
    have hTerm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        ∏ i ∈ S, dropVec n k ε i ≤ ε ^ (a - p) := by
      intro S hS
      have hCardS : S.card = a := (Finset.mem_powersetCard.mp hS).2
      set S_hi := S.filter (fun i : Fin n => ¬ (i : ℕ) < p)
      set S_lo := S.filter (fun i : Fin n => (i : ℕ) < p)
      have hLoLe : S_lo.card ≤ p := by
        have hSub : S_lo ⊆ Finset.univ.filter (fun i : Fin n => (i : ℕ) < p) := by
          intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
        have hCardI : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < p)).card = p := by
          have hEq : Finset.univ.filter (fun i : Fin n => (i : ℕ) < p) =
              Finset.univ.image (fun i : Fin p => (⟨i.val, by omega⟩ : Fin n)) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
            · rintro ⟨i, rfl⟩; exact i.isLt
          rw [hEq, Finset.card_image_of_injective]
          · simp
          · intro x y hxy; exact Fin.ext (by simpa using congrArg Fin.val hxy)
        exact le_trans (Finset.card_le_card hSub) (le_of_eq hCardI)
      have hHiGe : a - p ≤ S_hi.card := by
        have hAdd := Finset.card_filter_add_card_filter_not (s := S) (p := fun i : Fin n => (i : ℕ) < p)
        change S_lo.card + S_hi.card = S.card at hAdd
        omega
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun i : Fin n => (i : ℕ) < p)]
      have hProdLo : ∏ i ∈ S_lo, dropVec n k ε i = 1 :=
        Finset.prod_eq_one fun i hi => by simp [dropVec, (Finset.mem_filter.mp hi).2, p]
      have hProdHi : ∏ i ∈ S_hi, dropVec n k ε i = ε ^ S_hi.card := by
        calc ∏ i ∈ S_hi, dropVec n k ε i
            = ∏ _i ∈ S_hi, ε := Finset.prod_congr rfl (fun i hi => by
              have hnot : ¬ (i : ℕ) < p := (Finset.mem_filter.mp hi).2
              simp [dropVec, hnot, p])
          _ = ε ^ S_hi.card := Finset.prod_const ε
      change (∏ i ∈ S_lo, dropVec n k ε i) * (∏ i ∈ S_hi, dropVec n k ε i) ≤ ε ^ (a - p)
      rw [hProdLo, one_mul, hProdHi]
      exact pow_le_pow_of_le_one hε0.le hε1 hHiGe
    calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a, ∏ i ∈ S, dropVec n k ε i
        ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard a, ε ^ (a - p) :=
          Finset.sum_le_sum hTerm
      _ = ((n.choose a : ℕ) : ℝ) * ε ^ (a - p) := by simp
  -- Lower bound elemSym b (dropVec n k ε) ≥ ε ^ (b - p) using S₀ = {i : Fin n | i.val < b}
  have hDenGe : ε ^ (b - p) ≤ elemSym b (dropVec n k ε) := by
    set S₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) < b)
    have hCardS₀ : S₀.card = b := by
      have hEq : S₀ = Finset.univ.image (fun i : Fin b => (⟨i.val, by omega⟩ : Fin n)) := by
        ext x
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [hEq, Finset.card_image_of_injective]
      · simp
      · intro x y hxy; exact Fin.ext (by simpa using congrArg Fin.val hxy)
    have hMemS₀ : S₀ ∈ (Finset.univ : Finset (Fin n)).powersetCard b :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hCardS₀⟩
    have hProdS₀ : ∏ i ∈ S₀, dropVec n k ε i = ε ^ (b - p) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S₀ (fun i : Fin n => (i : ℕ) < p)]
      have h1 : ∏ i ∈ S₀.filter (fun i : Fin n => (i : ℕ) < p), dropVec n k ε i = 1 :=
        Finset.prod_eq_one fun i hi => by simp [dropVec, (Finset.mem_filter.mp hi).2, p]
      have hCardHi : (S₀.filter (fun i : Fin n => ¬ (i : ℕ) < p)).card = b - p := by
        have hEq : S₀.filter (fun i : Fin n => ¬ (i : ℕ) < p) =
            Finset.univ.image (fun i : Fin (b - p) => (⟨p + i.val, by omega⟩ : Fin n)) := by
          ext x
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨hxb, hxge⟩; exact ⟨⟨x.val - p, by omega⟩, by ext; dsimp; omega⟩
          · rintro ⟨i, rfl⟩; dsimp; omega
        rw [hEq, Finset.card_image_of_injective]
        · simp
        · intro x y hxy; exact Fin.ext (by have := congrArg Fin.val hxy; dsimp at this; omega)
      have h2 : ∏ i ∈ S₀.filter (fun i : Fin n => ¬ (i : ℕ) < p), dropVec n k ε i = ε ^ (b - p) := by
        calc ∏ i ∈ S₀.filter (fun i : Fin n => ¬ (i : ℕ) < p), dropVec n k ε i
            = ∏ _i ∈ S₀.filter (fun i : Fin n => ¬ (i : ℕ) < p), ε := Finset.prod_congr rfl (fun i hi => by
              have hnot : ¬ (i : ℕ) < p := (Finset.mem_filter.mp hi).2
              simp [dropVec, hnot, p])
          _ = ε ^ (S₀.filter (fun i : Fin n => ¬ (i : ℕ) < p)).card := Finset.prod_const ε
          _ = ε ^ (b - p) := by rw [hCardHi]
      rw [h1, one_mul, h2]
    unfold elemSym
    have hSingle := Finset.single_le_sum (f := fun S => ∏ i ∈ S, dropVec n k ε i)
      (fun S _ => Finset.prod_nonneg fun i _ => (isPosVec_dropVec hkn hε0 i).le) hMemS₀
    rwa [hProdS₀] at hSingle
  have hDenPos : 0 < ε ^ (b - p) := pow_pos hε0 _
  have hExpGe1 : 1 ≤ (a - p) - (b - p) := by omega
  have hPowLe : ε ^ (a - p) / ε ^ (b - p) ≤ ε := by
    have hSub : a - p = (b - p) + ((a - p) - (b - p)) := by omega
    rw [hSub, pow_add, mul_div_cancel_left₀ _ hDenPos.ne']
    have h1 := pow_le_pow_of_le_one hε0.le hε1 hExpGe1
    simpa using h1
  calc elemSym a (dropVec n k ε) / elemSym b (dropVec n k ε)
      ≤ (((n.choose a : ℕ) : ℝ) * ε ^ (a - p)) / ε ^ (b - p) :=
        div_le_div₀ (by positivity) hNumLe hDenPos hDenGe
    _ = ((n.choose a : ℕ) : ℝ) * (ε ^ (a - p) / ε ^ (b - p)) := by ring
    _ ≤ ((n.choose a : ℕ) : ℝ) * ε := mul_le_mul_of_nonneg_left hPowLe (Nat.cast_nonneg _)

lemma centralElemSymQuot_odd_eq {r : ℕ} {y : Fin (2 * r + 1) → ℝ} (_hden : elemSym r y ≠ 0) :
    centralElemSymQuot (2 * r + 1) y = elemSymQuot (2 * r + 1) (r + 1) y := by
  unfold centralElemSymQuot elemSymQuot
  have h1 : (2 * r + 1) % 2 = 1 := by omega
  have h2 : (2 * r + 1) / 2 = r := by omega
  simp [h1, h2]

lemma centralElemSymQuot_even_eq {r : ℕ} (_hr : 1 ≤ r) {y : Fin (2 * r) → ℝ}
    (_hden : 0 < elemSym (r - 1) y) (_hnum : 0 ≤ elemSym (r + 1) y) :
    centralElemSymQuot (2 * r) y = Real.sqrt (elemSym (r + 1) y / elemSym (r - 1) y) := by
  unfold centralElemSymQuot
  have h2 : (2 * r) / 2 = r := by omega
  simp [h2]

lemma centralElemSymQuot_even_telescope {r : ℕ} (hr : 1 ≤ r) {y : Fin (2 * r) → ℝ}
    (hy : IsPosVec y) :
    centralElemSymQuot (2 * r) y = Real.sqrt (elemSymQuot (2 * r) (r + 1) y * elemSymQuot (2 * r) r y) := by
  rw [centralElemSymQuot_even_eq hr (elemSym_pos (by omega) hy) (elemSym_pos (by omega) hy).le]
  unfold elemSymQuot
  have hErPos : 0 < elemSym r y := elemSym_pos (by omega) hy
  have hSub : r + 1 - 1 = r := by omega
  rw [hSub]
  congr 1
  field_simp

lemma centralElemSymQuot_core_props {n : ℕ} (hn : 2 ≤ n) :
    IsConcaveYieldAggregator (centralElemSymQuot n) ∧
    IsStrictMonoCoordOnPos (centralElemSymQuot n) ∧
    (∀ y : Fin n → ℝ, IsPosVec y → centralElemSymQuot n y * centralElemSymQuot n (invVec y) = 1) ∧
    dualDistortion (centralElemSymQuot n) = 1 := by
  -- Split by parity n = 2r + 1 vs n = 2r
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · -- Even n = 2 * r (r ≥ 1)
    have hr : 1 ≤ r := by omega
    have hPos : IsPosMap (centralElemSymQuot (2 * r)) := fun y hy => by
      rw [centralElemSymQuot_even_eq hr (elemSym_pos (by omega) hy) (elemSym_pos (by omega) hy).le]
      exact Real.sqrt_pos.mpr (div_pos (elemSym_pos (by omega) hy) (elemSym_pos (by omega) hy))
    have hSym : IsSymmetric (centralElemSymQuot (2 * r)) := fun π y hy => by
      have hyπ : IsPosVec (y ∘ π) := isPosVec_comp_perm hy π
      rw [centralElemSymQuot_even_eq hr (elemSym_pos (by omega) hyπ) (elemSym_pos (by omega) hyπ).le,
        centralElemSymQuot_even_eq hr (elemSym_pos (by omega) hy) (elemSym_pos (by omega) hy).le,
        elemSym_comp_perm, elemSym_comp_perm]
    have hHom : IsPosHomog (centralElemSymQuot (2 * r)) := fun c y hc hy => by
      rw [centralElemSymQuot_even_telescope hr (isPosVec_const_mul hc hy),
        centralElemSymQuot_even_telescope hr hy,
        elemSymQuot_isPosHomog (by omega) (by omega) c y hc hy,
        elemSymQuot_isPosHomog (by omega) (by omega) c y hc hy]
      have hEq : c * elemSymQuot (2 * r) (r + 1) y * (c * elemSymQuot (2 * r) r y) =
          c ^ 2 * (elemSymQuot (2 * r) (r + 1) y * elemSymQuot (2 * r) r y) := by ring
      rw [hEq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    have hNorm : IsNormalized (centralElemSymQuot (2 * r)) := by
      unfold IsNormalized
      have h1pos : IsPosVec (onesVec (2 * r)) := isPosVec_onesVec (2 * r)
      rw [centralElemSymQuot_even_eq hr (elemSym_pos (by omega) h1pos) (elemSym_pos (by omega) h1pos).le,
        elemSym_onesVec, elemSym_onesVec]
      have hSymChoose : (2 * r).choose (r + 1) = (2 * r).choose (r - 1) := by
        have h := Nat.choose_symm (by omega : r - 1 ≤ 2 * r)
        have hsub : 2 * r - (r - 1) = r + 1 := by omega
        rw [hsub] at h; exact h
      have hPosCh : (0 : ℝ) < ((2 * r).choose (r - 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      rw [hSymChoose, div_self hPosCh.ne', Real.sqrt_one]
    have hML1 := elemSymQuot_marcusLopes_ind (r + 1) (by omega) (2 * r) (by omega)
    have hML0 := elemSymQuot_marcusLopes_ind r (by omega) (2 * r) (by omega)
    have hStrictMono : IsStrictMonoCoordOnPos (centralElemSymQuot (2 * r)) := by
      intro y z hy hz hle hex
      rw [centralElemSymQuot_even_telescope hr hy, centralElemSymQuot_even_telescope hr hz]
      apply Real.sqrt_lt_sqrt (mul_nonneg (elemSymQuot_pos (by omega) (by omega) hy).le
        (elemSymQuot_pos (by omega) (by omega) hy).le)
      exact mul_lt_mul'' (hML1.2 y z hy hz hle hex) (hML0.2 y z hy hz hle hex)
        (elemSymQuot_pos (by omega) (by omega) hy).le (elemSymQuot_pos (by omega) (by omega) hy).le
    have hMono : IsMonotoneOnPos (centralElemSymQuot (2 * r)) := by
      intro y z hy hz hle
      by_cases heq : y = z
      · rw [heq]
      · have hex : ∃ i, y i < z i := by
          by_contra hno; push Not at hno
          exact heq (funext fun i => le_antisymm (hle i) (hno i))
        exact (hStrictMono y z hy hz hle hex).le
    have hSup : IsSuperadditiveOnPos (centralElemSymQuot (2 * r)) := by
      intro u v hu hv
      rw [centralElemSymQuot_even_telescope hr hu, centralElemSymQuot_even_telescope hr hv,
        centralElemSymQuot_even_telescope hr (isPosVec_add hu hv)]
      have hCS := sqrt_mul_superadditive
        (elemSymQuot_pos (k := r + 1) (by omega) (by omega) hu).le
        (elemSymQuot_pos (k := r) (by omega) (by omega) hu).le
        (elemSymQuot_pos (k := r + 1) (by omega) (by omega) hv).le
        (elemSymQuot_pos (k := r) (by omega) (by omega) hv).le
      refine le_trans hCS (Real.sqrt_le_sqrt ?_)
      exact mul_le_mul (hML1.1 u v hu hv) (hML0.1 u v hu hv)
        (add_nonneg (elemSymQuot_pos (by omega) (by omega) hu).le
          (elemSymQuot_pos (by omega) (by omega) hv).le)
        (elemSymQuot_pos (by omega) (by omega) (isPosVec_add hu hv)).le
    have hConc : IsConcaveOnPos (centralElemSymQuot (2 * r)) :=
      isConcaveOnPos_of_superadditive_homog hHom hSup
    have hSelfDual : ∀ y : Fin (2 * r) → ℝ, IsPosVec y →
        centralElemSymQuot (2 * r) y * centralElemSymQuot (2 * r) (invVec y) = 1 := by
      intro y hy
      have hyInv : IsPosVec (invVec y) := isPosVec_invVec hy
      rw [centralElemSymQuot_even_eq hr (elemSym_pos (by omega) hy) (elemSym_pos (by omega) hy).le,
        centralElemSymQuot_even_eq hr (elemSym_pos (by omega) hyInv) (elemSym_pos (by omega) hyInv).le,
        elemSym_invVec (by omega) hy, elemSym_invVec (by omega) hy]
      have hSub1 : 2 * r - (r + 1) = r - 1 := by omega
      have hSub2 : 2 * r - (r - 1) = r + 1 := by omega
      rw [hSub1, hSub2]
      have hP : 0 < ∏ i : Fin (2 * r), y i := Finset.prod_pos fun i _ => hy i
      have hA : 0 < elemSym (r + 1) y := elemSym_pos (by omega) hy
      have hB : 0 < elemSym (r - 1) y := elemSym_pos (by omega) hy
      rw [← Real.sqrt_mul (div_nonneg hA.le hB.le)]
      have hOne : (elemSym (r + 1) y / elemSym (r - 1) y) *
          ((elemSym (r - 1) y / ∏ i : Fin (2 * r), y i) /
           (elemSym (r + 1) y / ∏ i : Fin (2 * r), y i)) = 1 := by
        field_simp
      rw [hOne, Real.sqrt_one]
    exact ⟨⟨⟨hPos, hSym, hHom, hMono, hNorm⟩, hConc⟩, hStrictMono, hSelfDual,
      dualDistortion_eq_one_of_selfDual hPos hSelfDual⟩
  · -- Odd n = 2 * r + 1 (r ≥ 1)
    have hr : 1 ≤ r := by omega
    have hEqPos : ∀ y : Fin (2 * r + 1) → ℝ, IsPosVec y →
        centralElemSymQuot (2 * r + 1) y = elemSymQuot (2 * r + 1) (r + 1) y :=
      fun y hy => centralElemSymQuot_odd_eq (elemSym_pos (by omega) hy).ne'
    have hML := elemSymQuot_marcusLopes_ind (r + 1) (by omega) (2 * r + 1) (by omega)
    have hPos : IsPosMap (centralElemSymQuot (2 * r + 1)) := fun y hy => by
      rw [hEqPos y hy]; exact elemSymQuot_pos (by omega) (by omega) hy
    have hSym : IsSymmetric (centralElemSymQuot (2 * r + 1)) := fun π y hy => by
      rw [hEqPos _ (isPosVec_comp_perm hy π), hEqPos y hy]
      unfold elemSymQuot; rw [elemSym_comp_perm, elemSym_comp_perm]
    have hHom : IsPosHomog (centralElemSymQuot (2 * r + 1)) := fun c y hc hy => by
      rw [hEqPos _ (isPosVec_const_mul hc hy), hEqPos y hy]
      exact elemSymQuot_isPosHomog (by omega) (by omega) c y hc hy
    have hStrictMono : IsStrictMonoCoordOnPos (centralElemSymQuot (2 * r + 1)) :=
      fun y z hy hz hle hex => by
        rw [hEqPos y hy, hEqPos z hz]; exact hML.2 y z hy hz hle hex
    have hMono : IsMonotoneOnPos (centralElemSymQuot (2 * r + 1)) := by
      intro y z hy hz hle
      by_cases heq : y = z
      · rw [heq]
      · have hex : ∃ i, y i < z i := by
          by_contra hno; push Not at hno
          exact heq (funext fun i => le_antisymm (hle i) (hno i))
        exact (hStrictMono y z hy hz hle hex).le
    have hNorm : IsNormalized (centralElemSymQuot (2 * r + 1)) := by
      unfold IsNormalized
      rw [hEqPos _ (isPosVec_onesVec (2 * r + 1))]; unfold elemSymQuot
      rw [Nat.add_sub_cancel, elemSym_onesVec, elemSym_onesVec]
      have hSymChoose : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r := by
        have h := Nat.choose_symm (by omega : r ≤ 2 * r + 1)
        have hsub : 2 * r + 1 - r = r + 1 := by omega
        rw [hsub] at h; exact h
      have hPosCh : (0 : ℝ) < ((2 * r + 1).choose r : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      rw [hSymChoose, div_self hPosCh.ne']
    have hSup : IsSuperadditiveOnPos (centralElemSymQuot (2 * r + 1)) := fun u v hu hv => by
      rw [hEqPos _ (isPosVec_add hu hv), hEqPos u hu, hEqPos v hv]
      exact hML.1 u v hu hv
    have hConc : IsConcaveOnPos (centralElemSymQuot (2 * r + 1)) :=
      isConcaveOnPos_of_superadditive_homog hHom hSup
    have hSelfDual : ∀ y : Fin (2 * r + 1) → ℝ, IsPosVec y →
        centralElemSymQuot (2 * r + 1) y * centralElemSymQuot (2 * r + 1) (invVec y) = 1 := by
      intro y hy
      rw [hEqPos y hy, hEqPos (invVec y) (isPosVec_invVec hy)]; unfold elemSymQuot
      rw [Nat.add_sub_cancel, elemSym_invVec (by omega) hy, elemSym_invVec (by omega) hy]
      have hSub1 : 2 * r + 1 - (r + 1) = r := by omega
      have hSub2 : 2 * r + 1 - r = r + 1 := by omega
      rw [hSub1, hSub2]
      have hP : 0 < ∏ i : Fin (2 * r + 1), y i := Finset.prod_pos fun i _ => hy i
      have hA : 0 < elemSym (r + 1) y := elemSym_pos (by omega) hy
      have hB : 0 < elemSym r y := elemSym_pos (by omega) hy
      field_simp
    exact ⟨⟨⟨hPos, hSym, hHom, hMono, hNorm⟩, hConc⟩, hStrictMono, hSelfDual,
      dualDistortion_eq_one_of_selfDual hPos hSelfDual⟩

lemma choose_ratio_succ_real {p j : ℕ} (hj : j + 1 ≤ p) :
    ((p.choose (j + 1) : ℕ) : ℝ) / ((p.choose j : ℕ) : ℝ) =
      ((p : ℝ) - (j : ℝ)) / ((j : ℝ) + 1) := by
  have hNat : (j + 1) * p.choose (j + 1) = (p - j) * p.choose j := by
    have h := Nat.choose_succ_right_eq p j
    linarith
  have hCast : ((j : ℝ) + 1) * ((p.choose (j + 1) : ℕ) : ℝ) =
      ((p : ℝ) - (j : ℝ)) * ((p.choose j : ℕ) : ℝ) := by
    have h : (((j + 1) * p.choose (j + 1) : ℕ) : ℝ) = (((p - j) * p.choose j : ℕ) : ℝ) := by
      exact_mod_cast hNat
    push_cast at h
    rw [Nat.cast_sub (by omega)] at h
    exact h
  have hDen1 : ((p.choose j : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hDen2 : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff hDen1 hDen2]
  linarith

/-- Theorem 14 (`centralElemSymQuotient_properties_and_gap`, Central Elementary Symmetric Quotient Aggregator `Q_n^*` and Exact Gap to `B_n`). -/
theorem centralElemSymQuotient_properties_and_gap :
    (∀ (n : ℕ), 2 ≤ n →
      IsConcaveYieldAggregator (centralElemSymQuot n) ∧
      IsStrictMonoCoordOnPos (centralElemSymQuot n) ∧
      (∀ y : Fin n → ℝ, IsPosVec y →
        centralElemSymQuot n y * centralElemSymQuot n (invVec y) = 1) ∧
      dualDistortion (centralElemSymQuot n) = 1) ∧
    (∀ (r : ℕ), 1 ≤ r →
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 * r + 1 →
        survivalFactor (centralElemSymQuot (2 * r + 1)) k =
          if k ≤ r then ((r : ℝ) + 1 - (k : ℝ)) / ((r : ℝ) + 1) else 0) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 * r →
        survivalFactor (centralElemSymQuot (2 * r)) k =
          if k ≤ r - 1 then
            Real.sqrt ((((r : ℝ) - (k : ℝ)) * ((r : ℝ) + 1 - (k : ℝ))) /
              ((r : ℝ) * ((r : ℝ) + 1)))
          else 0)) ∧
    (∀ (r : ℕ), 1 ≤ r →
      survivalFactor (centralElemSymQuot (2 * r + 1)) r = 1 / ((r : ℝ) + 1) ∧
      survivalFactor (centralElemSymQuot (2 * r + 1)) r =
        survivalFactor (balancedDeviationMean (2 * r + 1)) r ∧
      ∀ k : ℕ, 1 ≤ k → k < r →
        survivalFactor (balancedDeviationMean (2 * r + 1)) k -
            survivalFactor (centralElemSymQuot (2 * r + 1)) k =
          ((k : ℝ) * ((r : ℝ) - (k : ℝ))) / ((2 * (r : ℝ) + 1 - (k : ℝ)) * ((r : ℝ) + 1)) ∧
        0 < survivalFactor (balancedDeviationMean (2 * r + 1)) k -
            survivalFactor (centralElemSymQuot (2 * r + 1)) k) ∧
    (∀ (r : ℕ), 2 ≤ r → ∀ k : ℕ, 1 ≤ k → k ≤ r - 1 →
      let d : ℝ := (r : ℝ) - (k : ℝ)
      survivalFactor (balancedDeviationMean (2 * r)) k ^ 2 -
          survivalFactor (centralElemSymQuot (2 * r)) k ^ 2 =
        (d * ((r : ℝ) - d) * ((3 * d - 1) * (r : ℝ) + d * (d + 1))) /
          (((r : ℝ) + d) ^ 2 * (r : ℝ) * ((r : ℝ) + 1)) ∧
      0 < survivalFactor (balancedDeviationMean (2 * r)) k ^ 2 -
          survivalFactor (centralElemSymQuot (2 * r)) k ^ 2) := by
  have hCore : ∀ (n : ℕ), 2 ≤ n →
      IsConcaveYieldAggregator (centralElemSymQuot n) ∧
      IsStrictMonoCoordOnPos (centralElemSymQuot n) ∧
      (∀ y : Fin n → ℝ, IsPosVec y →
        centralElemSymQuot n y * centralElemSymQuot n (invVec y) = 1) ∧
      dualDistortion (centralElemSymQuot n) = 1 :=
    fun n hn => centralElemSymQuot_core_props hn
  have hSurv : ∀ (r : ℕ), 1 ≤ r →
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 * r + 1 →
        survivalFactor (centralElemSymQuot (2 * r + 1)) k =
          if k ≤ r then ((r : ℝ) + 1 - (k : ℝ)) / ((r : ℝ) + 1) else 0) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 * r →
        survivalFactor (centralElemSymQuot (2 * r)) k =
          if k ≤ r - 1 then
            Real.sqrt ((((r : ℝ) - (k : ℝ)) * ((r : ℝ) + 1 - (k : ℝ))) /
              ((r : ℝ) * ((r : ℝ) + 1)))
          else 0) := by
    intro r hr
    constructor
    · -- Odd n = 2r + 1
      intro k hk1 hkn
      have hAgg := (hCore (2 * r + 1) (by omega)).1
      split_ifs with hkr
      · set p : ℕ := 2 * r + 1 - k
        set target : ℝ := ((r : ℝ) + 1 - (k : ℝ)) / ((r : ℝ) + 1)
        have hTargetEq : target = ((p.choose (r + 1) : ℕ) : ℝ) / ((p.choose r : ℕ) : ℝ) := by
          rw [choose_ratio_succ_real (by omega)]
          dsimp [target, p]
          rw [Nat.cast_sub hkn]; push_cast; ring
        have hChA : (0 : ℝ) < ((p.choose (r + 1) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hChB : (0 : ℝ) < ((p.choose r : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        -- For every ε > 0, centralElemSymQuot (2*r+1) (dropVec (2*r+1) k ε) ≥ target (by monotonicity + limit)
        have hLim : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
            centralElemSymQuot (2 * r + 1) (dropVec (2 * r + 1) k ε) < target + δ := by
          intro δ hδ
          set C : ℝ := (((2 * r + 1).choose (r + 1) : ℕ) : ℝ)
          set ε : ℝ := min (1 / 2) (δ * ((p.choose r : ℕ) : ℝ) / (2 * (C + 1)))
          have hεPos : 0 < ε := lt_min (by norm_num) (by positivity)
          have hεLe1 : ε ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
          refine ⟨ε, hεPos, ?_⟩
          rw [centralElemSymQuot_odd_eq (elemSym_pos (by omega) (isPosVec_dropVec hkn hεPos)).ne']
          unfold elemSymQuot
          rw [Nat.add_sub_cancel]
          have hNum := (elemSym_dropVec_bounds (n := 2 * r + 1) (k := k) (j := r + 1) hkn hεPos hεLe1).2
          have hDen := (elemSym_dropVec_bounds (n := 2 * r + 1) (k := k) (j := r) hkn hεPos hεLe1).1
          have hDivLe : elemSym (r + 1) (dropVec (2 * r + 1) k ε) /
              elemSym r (dropVec (2 * r + 1) k ε) ≤
              (((p.choose (r + 1) : ℕ) : ℝ) + C * ε) / ((p.choose r : ℕ) : ℝ) :=
            div_le_div₀ (by positivity) hNum hChB hDen
          rw [add_div, ← hTargetEq] at hDivLe
          have hSmall : C * ε / ((p.choose r : ℕ) : ℝ) < δ := by
            have h1 : ε ≤ δ * ((p.choose r : ℕ) : ℝ) / (2 * (C + 1)) := min_le_right _ _
            have hCnn : 0 ≤ C := Nat.cast_nonneg _
            have h2 : C * ε ≤ C * (δ * ((p.choose r : ℕ) : ℝ) / (2 * (C + 1))) :=
              mul_le_mul_of_nonneg_left h1 hCnn
            have h3 : C * (δ * ((p.choose r : ℕ) : ℝ) / (2 * (C + 1))) <
                δ * ((p.choose r : ℕ) : ℝ) := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              nlinarith [mul_pos hδ hChB]
            exact (div_lt_iff₀ hChB).mpr (lt_of_le_of_lt h2 h3)
          linarith
        have hGe : ∀ ε : ℝ, 0 < ε → target ≤ centralElemSymQuot (2 * r + 1) (dropVec (2 * r + 1) k ε) := by
          intro ε hε
          -- By monotonicity, ψ(dropVec ε) ≥ ψ(dropVec ε') for any 0 < ε' ≤ ε, and as ε' → 0⁺
          -- elemSym (r+1) ≥ p.choose (r+1) while elemSym r ≤ p.choose r + C' * ε'
          by_contra hlt
          push Not at hlt
          set gap : ℝ := target - centralElemSymQuot (2 * r + 1) (dropVec (2 * r + 1) k ε)
          have hGapPos : 0 < gap := by linarith
          set C' : ℝ := (((2 * r + 1).choose r : ℕ) : ℝ)
          set ε' : ℝ := min ε (min (1 / 2) (gap * ((p.choose r : ℕ) : ℝ) ^ 2 /
            (2 * ((p.choose (r + 1) : ℕ) : ℝ) * (C' + 1))))
          have hε'Pos : 0 < ε' := lt_min hε (lt_min (by norm_num) (by positivity))
          have hε'Leε : ε' ≤ ε := min_le_left _ _
          have hε'Le1 : ε' ≤ 1 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by norm_num))
          have hMonoLe : centralElemSymQuot (2 * r + 1) (dropVec (2 * r + 1) k ε') ≤
              centralElemSymQuot (2 * r + 1) (dropVec (2 * r + 1) k ε) := by
            apply hAgg.1.2.2.2.1 _ _ (isPosVec_dropVec hkn hε'Pos) (isPosVec_dropVec hkn hε)
            intro i; unfold dropVec; split_ifs; exact le_rfl; exact hε'Leε
          have hDenPos' : 0 < elemSym r (dropVec (2 * r + 1) k ε') :=
            elemSym_pos (by omega) (isPosVec_dropVec hkn hε'Pos)
          rw [centralElemSymQuot_odd_eq hDenPos'.ne'] at hMonoLe
          unfold elemSymQuot at hMonoLe
          rw [Nat.add_sub_cancel] at hMonoLe
          have hNum := (elemSym_dropVec_bounds (n := 2 * r + 1) (k := k) (j := r + 1) hkn hε'Pos hε'Le1).1
          have hDen := (elemSym_dropVec_bounds (n := 2 * r + 1) (k := k) (j := r) hkn hε'Pos hε'Le1).2
          have hDivGe : ((p.choose (r + 1) : ℕ) : ℝ) / (((p.choose r : ℕ) : ℝ) + C' * ε') ≤
              elemSym (r + 1) (dropVec (2 * r + 1) k ε') / elemSym r (dropVec (2 * r + 1) k ε') :=
            div_le_div₀ (elemSym_pos (by omega) (isPosVec_dropVec hkn hε'Pos)).le hNum hDenPos' hDen
          -- Show target - p.choose(r+1)/(p.choose r + C' * ε') < gap
          have hDiff : target - ((p.choose (r + 1) : ℕ) : ℝ) / (((p.choose r : ℕ) : ℝ) + C' * ε') =
              ((p.choose (r + 1) : ℕ) : ℝ) * C' * ε' /
              (((p.choose r : ℕ) : ℝ) * (((p.choose r : ℕ) : ℝ) + C' * ε')) := by
            rw [hTargetEq]
            have h1 : ((p.choose r : ℕ) : ℝ) + C' * ε' ≠ 0 := by positivity
            field_simp; ring
          have hDiffLt : target - ((p.choose (r + 1) : ℕ) : ℝ) / (((p.choose r : ℕ) : ℝ) + C' * ε') < gap := by
            rw [hDiff]
            have hC'nonneg : 0 ≤ C' := Nat.cast_nonneg _
            have hDenGeSq : ((p.choose r : ℕ) : ℝ) ^ 2 ≤
                ((p.choose r : ℕ) : ℝ) * (((p.choose r : ℕ) : ℝ) + C' * ε') := by
              nlinarith [mul_nonneg hC'nonneg hε'Pos.le]
            have h1 : ((p.choose (r + 1) : ℕ) : ℝ) * C' * ε' /
                (((p.choose r : ℕ) : ℝ) * (((p.choose r : ℕ) : ℝ) + C' * ε')) ≤
                ((p.choose (r + 1) : ℕ) : ℝ) * C' * ε' / ((p.choose r : ℕ) : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hChB) hDenGeSq
            have hε'Bnd : ε' ≤ gap * ((p.choose r : ℕ) : ℝ) ^ 2 /
                (2 * ((p.choose (r + 1) : ℕ) : ℝ) * (C' + 1)) :=
              le_trans (min_le_right _ _) (min_le_right _ _)
            have h2 : ((p.choose (r + 1) : ℕ) : ℝ) * C' * ε' / ((p.choose r : ℕ) : ℝ) ^ 2 < gap := by
              rw [div_lt_iff₀ (sq_pos_of_pos hChB)]
              have h3 := mul_le_mul_of_nonneg_left hε'Bnd (by positivity :
                0 ≤ ((p.choose (r + 1) : ℕ) : ℝ) * C')
              have h4 : ((p.choose (r + 1) : ℕ) : ℝ) * C' *
                  (gap * ((p.choose r : ℕ) : ℝ) ^ 2 / (2 * ((p.choose (r + 1) : ℕ) : ℝ) * (C' + 1))) <
                  gap * ((p.choose r : ℕ) : ℝ) ^ 2 := by
                have hSimpl : ((p.choose (r + 1) : ℕ) : ℝ) * C' *
                    (gap * ((p.choose r : ℕ) : ℝ) ^ 2 / (2 * ((p.choose (r + 1) : ℕ) : ℝ) * (C' + 1))) =
                    (C' / (2 * (C' + 1))) * (gap * ((p.choose r : ℕ) : ℝ) ^ 2) := by
                  field_simp
                rw [hSimpl]
                have hFracLt1 : C' / (2 * (C' + 1)) < 1 := by
                  rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) ((2 * r + 1).choose r)]
                nlinarith [mul_pos hGapPos (sq_pos_of_pos hChB)]
              linarith
            exact lt_of_le_of_lt h1 h2
          linarith
        exact survivalFactor_eq_of_tendsto_ge hkn target hGe hLim
      · -- k ≥ r + 1: survival factor = 0
        apply survivalFactor_eq_of_tendsto_ge hkn 0
        · intro ε hε; exact (hAgg.1.1 _ (isPosVec_dropVec hkn hε)).le
        · intro δ hδ
          set C : ℝ := (((2 * r + 1).choose (r + 1) : ℕ) : ℝ)
          set ε : ℝ := min (1 / 2) (δ / (2 * (C + 1)))
          have hεPos : 0 < ε := lt_min (by norm_num) (by positivity)
          have hεLe1 : ε ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
          refine ⟨ε, hεPos, ?_⟩
          rw [centralElemSymQuot_odd_eq (elemSym_pos (by omega) (isPosVec_dropVec hkn hεPos)).ne']
          unfold elemSymQuot
          rw [Nat.add_sub_cancel]
          have hVan := elemSym_dropVec_vanish_ratio (n := 2 * r + 1) (k := k) (a := r + 1) (b := r)
            hkn (by omega) (by omega) (by omega) hεPos hεLe1
          have hSmall : C * ε < δ := by
            have h1 : ε ≤ δ / (2 * (C + 1)) := min_le_right _ _
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ C)
            have h3 : C * (δ / (2 * (C + 1))) < δ := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              nlinarith [Nat.cast_nonneg (α := ℝ) ((2 * r + 1).choose (r + 1))]
            linarith
          linarith
    · -- Even n = 2r
      intro k hk1 hkn
      have hAgg := (hCore (2 * r) (by omega)).1
      split_ifs with hkr
      · set p : ℕ := 2 * r - k
        set ratio : ℝ := (((r : ℝ) - (k : ℝ)) * ((r : ℝ) + 1 - (k : ℝ))) /
            ((r : ℝ) * ((r : ℝ) + 1))
        set target : ℝ := Real.sqrt ratio
        have hRatioEq : ratio = ((p.choose (r + 1) : ℕ) : ℝ) / ((p.choose (r - 1) : ℕ) : ℝ) := by
          have h1 := choose_ratio_succ_real (p := p) (j := r) (by omega)
          have h2 := choose_ratio_succ_real (p := p) (j := r - 1) (by omega)
          have hrSub : r - 1 + 1 = r := by omega
          rw [hrSub] at h2
          have hChRne : ((p.choose r : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
          have hMul : ((p.choose (r + 1) : ℕ) : ℝ) / ((p.choose (r - 1) : ℕ) : ℝ) =
              (((p.choose (r + 1) : ℕ) : ℝ) / ((p.choose r : ℕ) : ℝ)) *
              (((p.choose r : ℕ) : ℝ) / ((p.choose (r - 1) : ℕ) : ℝ)) := by
            field_simp
          rw [hMul, h1, h2]
          dsimp [ratio, p]
          rw [Nat.cast_sub hkn, Nat.cast_sub hr]
          push_cast
          have hrNe : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hr1Ne : (r : ℝ) + 1 ≠ 0 := by positivity
          have hrSub1 : (r : ℝ) - 1 + 1 = (r : ℝ) := by ring
          rw [hrSub1]
          field_simp [hrNe, hr1Ne]; ring
        have hChA : (0 : ℝ) < ((p.choose (r + 1) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hChB : (0 : ℝ) < ((p.choose (r - 1) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hRatioPos : 0 < ratio := by rw [hRatioEq]; exact div_pos hChA hChB
        have hLim : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
            centralElemSymQuot (2 * r) (dropVec (2 * r) k ε) < target + δ := by
          intro δ hδ
          set C : ℝ := (((2 * r).choose (r + 1) : ℕ) : ℝ)
          set ε : ℝ := min (1 / 2) (δ ^ 2 * ((p.choose (r - 1) : ℕ) : ℝ) / (2 * (C + 1)))
          have hεPos : 0 < ε := lt_min (by norm_num) (by positivity)
          have hεLe1 : ε ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
          refine ⟨ε, hεPos, ?_⟩
          rw [centralElemSymQuot_even_eq hr
            (elemSym_pos (by omega) (isPosVec_dropVec hkn hεPos))
            (elemSym_pos (by omega) (isPosVec_dropVec hkn hεPos)).le]
          have hNum := (elemSym_dropVec_bounds (n := 2 * r) (k := k) (j := r + 1) hkn hεPos hεLe1).2
          have hDen := (elemSym_dropVec_bounds (n := 2 * r) (k := k) (j := r - 1) hkn hεPos hεLe1).1
          have hDivLe : elemSym (r + 1) (dropVec (2 * r) k ε) /
              elemSym (r - 1) (dropVec (2 * r) k ε) ≤
              ratio + C * ε / ((p.choose (r - 1) : ℕ) : ℝ) := by
            have h1 := div_le_div₀ (by positivity) hNum hChB hDen
            rwa [add_div, ← hRatioEq] at h1
          have hSmall : C * ε / ((p.choose (r - 1) : ℕ) : ℝ) < δ ^ 2 := by
            have h1 : ε ≤ δ ^ 2 * ((p.choose (r - 1) : ℕ) : ℝ) / (2 * (C + 1)) := min_le_right _ _
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ C)
            have h3 : C * (δ ^ 2 * ((p.choose (r - 1) : ℕ) : ℝ) / (2 * (C + 1))) <
                δ ^ 2 * ((p.choose (r - 1) : ℕ) : ℝ) := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              nlinarith [mul_pos (sq_pos_of_pos hδ) hChB,
                Nat.cast_nonneg (α := ℝ) ((2 * r).choose (r + 1))]
            exact (div_lt_iff₀ hChB).mpr (lt_of_le_of_lt h2 h3)
          have hTargetPos : 0 ≤ target := Real.sqrt_nonneg _
          rw [← Real.sqrt_sq (by linarith : 0 ≤ target + δ)]
          apply Real.sqrt_lt_sqrt (div_nonneg (elemSym_pos (by omega) (isPosVec_dropVec hkn hεPos)).le
            (elemSym_pos (by omega) (isPosVec_dropVec hkn hεPos)).le)
          have hSq : target ^ 2 = ratio := Real.sq_sqrt hRatioPos.le
          nlinarith
        have hGe : ∀ ε : ℝ, 0 < ε → target ≤ centralElemSymQuot (2 * r) (dropVec (2 * r) k ε) := by
          intro ε hε
          by_contra hlt
          push Not at hlt
          have hSqLt : centralElemSymQuot (2 * r) (dropVec (2 * r) k ε) ^ 2 < ratio := by
            have hpos := hAgg.1.1 (dropVec (2 * r) k ε) (isPosVec_dropVec hkn hε)
            have h1 := pow_lt_pow_left₀ hlt hpos.le (by norm_num : 2 ≠ 0)
            rwa [Real.sq_sqrt hRatioPos.le] at h1
          set gap : ℝ := ratio - centralElemSymQuot (2 * r) (dropVec (2 * r) k ε) ^ 2
          have hGapPos : 0 < gap := by linarith
          set C' : ℝ := (((2 * r).choose (r - 1) : ℕ) : ℝ)
          set ε' : ℝ := min ε (min (1 / 2) (gap * ((p.choose (r - 1) : ℕ) : ℝ) ^ 2 /
            (2 * ((p.choose (r + 1) : ℕ) : ℝ) * (C' + 1))))
          have hε'Pos : 0 < ε' := lt_min hε (lt_min (by norm_num) (by positivity))
          have hε'Leε : ε' ≤ ε := min_le_left _ _
          have hε'Le1 : ε' ≤ 1 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by norm_num))
          have hMonoLe : centralElemSymQuot (2 * r) (dropVec (2 * r) k ε') ≤
              centralElemSymQuot (2 * r) (dropVec (2 * r) k ε) := by
            apply hAgg.1.2.2.2.1 _ _ (isPosVec_dropVec hkn hε'Pos) (isPosVec_dropVec hkn hε)
            intro i; unfold dropVec; split_ifs; exact le_rfl; exact hε'Leε
          have hSqLe : elemSym (r + 1) (dropVec (2 * r) k ε') / elemSym (r - 1) (dropVec (2 * r) k ε') ≤
              centralElemSymQuot (2 * r) (dropVec (2 * r) k ε) ^ 2 := by
            have h1 := pow_le_pow_left₀ (hAgg.1.1 _ (isPosVec_dropVec hkn hε'Pos)).le hMonoLe 2
            rw [centralElemSymQuot_even_eq hr
                (elemSym_pos (by omega) (isPosVec_dropVec hkn hε'Pos))
                (elemSym_pos (by omega) (isPosVec_dropVec hkn hε'Pos)).le,
              Real.sq_sqrt (div_nonneg (elemSym_pos (by omega) (isPosVec_dropVec hkn hε'Pos)).le
                (elemSym_pos (by omega) (isPosVec_dropVec hkn hε'Pos)).le)] at h1
            exact h1
          have hNum := (elemSym_dropVec_bounds (n := 2 * r) (k := k) (j := r + 1) hkn hε'Pos hε'Le1).1
          have hDen := (elemSym_dropVec_bounds (n := 2 * r) (k := k) (j := r - 1) hkn hε'Pos hε'Le1).2
          have hDenPos' : 0 < elemSym (r - 1) (dropVec (2 * r) k ε') :=
            elemSym_pos (by omega) (isPosVec_dropVec hkn hε'Pos)
          have hDivGe : ((p.choose (r + 1) : ℕ) : ℝ) / (((p.choose (r - 1) : ℕ) : ℝ) + C' * ε') ≤
              elemSym (r + 1) (dropVec (2 * r) k ε') / elemSym (r - 1) (dropVec (2 * r) k ε') :=
            div_le_div₀ (elemSym_pos (by omega) (isPosVec_dropVec hkn hε'Pos)).le hNum hDenPos' hDen
          have hDiff : ratio - ((p.choose (r + 1) : ℕ) : ℝ) / (((p.choose (r - 1) : ℕ) : ℝ) + C' * ε') =
              ((p.choose (r + 1) : ℕ) : ℝ) * C' * ε' /
              (((p.choose (r - 1) : ℕ) : ℝ) * (((p.choose (r - 1) : ℕ) : ℝ) + C' * ε')) := by
            rw [hRatioEq]
            have h1 : ((p.choose (r - 1) : ℕ) : ℝ) + C' * ε' ≠ 0 := by positivity
            field_simp; ring
          have hDiffLt : ratio - ((p.choose (r + 1) : ℕ) : ℝ) / (((p.choose (r - 1) : ℕ) : ℝ) + C' * ε') < gap := by
            rw [hDiff]
            have hC'nonneg : 0 ≤ C' := Nat.cast_nonneg _
            have hDenGeSq : ((p.choose (r - 1) : ℕ) : ℝ) ^ 2 ≤
                ((p.choose (r - 1) : ℕ) : ℝ) * (((p.choose (r - 1) : ℕ) : ℝ) + C' * ε') := by
              nlinarith [mul_nonneg hC'nonneg hε'Pos.le]
            have h1 : ((p.choose (r + 1) : ℕ) : ℝ) * C' * ε' /
                (((p.choose (r - 1) : ℕ) : ℝ) * (((p.choose (r - 1) : ℕ) : ℝ) + C' * ε')) ≤
                ((p.choose (r + 1) : ℕ) : ℝ) * C' * ε' / ((p.choose (r - 1) : ℕ) : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hChB) hDenGeSq
            have hε'Bnd : ε' ≤ gap * ((p.choose (r - 1) : ℕ) : ℝ) ^ 2 /
                (2 * ((p.choose (r + 1) : ℕ) : ℝ) * (C' + 1)) :=
              le_trans (min_le_right _ _) (min_le_right _ _)
            have h2 : ((p.choose (r + 1) : ℕ) : ℝ) * C' * ε' / ((p.choose (r - 1) : ℕ) : ℝ) ^ 2 < gap := by
              rw [div_lt_iff₀ (sq_pos_of_pos hChB)]
              have h3 := mul_le_mul_of_nonneg_left hε'Bnd (by positivity :
                0 ≤ ((p.choose (r + 1) : ℕ) : ℝ) * C')
              have h4 : ((p.choose (r + 1) : ℕ) : ℝ) * C' *
                  (gap * ((p.choose (r - 1) : ℕ) : ℝ) ^ 2 / (2 * ((p.choose (r + 1) : ℕ) : ℝ) * (C' + 1))) <
                  gap * ((p.choose (r - 1) : ℕ) : ℝ) ^ 2 := by
                have hSimpl : ((p.choose (r + 1) : ℕ) : ℝ) * C' *
                    (gap * ((p.choose (r - 1) : ℕ) : ℝ) ^ 2 / (2 * ((p.choose (r + 1) : ℕ) : ℝ) * (C' + 1))) =
                    (C' / (2 * (C' + 1))) * (gap * ((p.choose (r - 1) : ℕ) : ℝ) ^ 2) := by
                  field_simp
                rw [hSimpl]
                have hFracLt1 : C' / (2 * (C' + 1)) < 1 := by
                  rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) ((2 * r).choose (r - 1))]
                nlinarith [mul_pos hGapPos (sq_pos_of_pos hChB)]
              linarith
            exact lt_of_le_of_lt h1 h2
          linarith
        exact survivalFactor_eq_of_tendsto_ge hkn target hGe hLim
      · -- k ≥ r: survival factor = 0
        apply survivalFactor_eq_of_tendsto_ge hkn 0
        · intro ε hε; exact (hAgg.1.1 _ (isPosVec_dropVec hkn hε)).le
        · intro δ hδ
          set C : ℝ := (((2 * r).choose (r + 1) : ℕ) : ℝ)
          set ε : ℝ := min (1 / 2) (δ ^ 2 / (2 * (C + 1)))
          have hεPos : 0 < ε := lt_min (by norm_num) (by positivity)
          have hεLe1 : ε ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
          refine ⟨ε, hεPos, ?_⟩
          rw [centralElemSymQuot_even_eq hr
            (elemSym_pos (by omega) (isPosVec_dropVec hkn hεPos))
            (elemSym_pos (by omega) (isPosVec_dropVec hkn hεPos)).le]
          have hVan := elemSym_dropVec_vanish_ratio (n := 2 * r) (k := k) (a := r + 1) (b := r - 1)
            hkn (by omega) (by omega) (by omega) hεPos hεLe1
          have hSmall : C * ε < δ ^ 2 := by
            have h1 : ε ≤ δ ^ 2 / (2 * (C + 1)) := min_le_right _ _
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ C)
            have h3 : C * (δ ^ 2 / (2 * (C + 1))) < δ ^ 2 := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              nlinarith [sq_pos_of_pos hδ, Nat.cast_nonneg (α := ℝ) ((2 * r).choose (r + 1))]
            linarith
          rw [zero_add, ← Real.sqrt_sq hδ.le]
          exact Real.sqrt_lt_sqrt (div_nonneg (elemSym_pos (by omega) (isPosVec_dropVec hkn hεPos)).le
            (elemSym_pos (by omega) (isPosVec_dropVec hkn hεPos)).le) (lt_of_le_of_lt hVan hSmall)
  refine ⟨hCore, hSurv, ?_, ?_⟩
  · -- Part 4 (Odd gap & maximal-index equality)
    intro r hr
    have hT5 := concave_duality_breakdown_tradeoff_and_balanced_mean.2 (2 * r + 1) (by omega)
    have hQ_r := (hSurv r hr).1 r hr (by omega)
    have hB_r := hT5.2.2.2.2.1 r hr (by omega)
    have hQval : survivalFactor (centralElemSymQuot (2 * r + 1)) r = 1 / ((r : ℝ) + 1) := by
      rw [hQ_r]; simp only [le_rfl, ↓reduceIte]; ring
    have hBval : survivalFactor (balancedDeviationMean (2 * r + 1)) r = 1 / ((r : ℝ) + 1) := by
      rw [hB_r]
      push_cast
      have h1 : (2 * (r : ℝ) + 1 - 2 * (r : ℝ)) / (2 * (r : ℝ) + 1 - (r : ℝ)) = 1 / ((r : ℝ) + 1) := by
        ring
      rw [h1, max_eq_left (by positivity)]
    refine ⟨hQval, by rw [hQval, hBval], ?_⟩
    intro k hk1 hkr
    have hQ_k := (hSurv r hr).1 k hk1 (by omega)
    have hB_k := hT5.2.2.2.2.1 k hk1 (by omega)
    rw [hQ_k, hB_k]
    simp only [hkr.le, ↓reduceIte]
    push_cast
    have hkLtR : (k : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hkr
    have hPosFrac : 0 ≤ (2 * (r : ℝ) + 1 - 2 * (k : ℝ)) / (2 * (r : ℝ) + 1 - (k : ℝ)) :=
      div_nonneg (by linarith) (by linarith)
    rw [max_eq_left hPosFrac]
    have hDiff : (2 * (r : ℝ) + 1 - 2 * (k : ℝ)) / (2 * (r : ℝ) + 1 - (k : ℝ)) -
        ((r : ℝ) + 1 - (k : ℝ)) / ((r : ℝ) + 1) =
        ((k : ℝ) * ((r : ℝ) - (k : ℝ))) / ((2 * (r : ℝ) + 1 - (k : ℝ)) * ((r : ℝ) + 1)) := by
      have h1 : 2 * (r : ℝ) + 1 - (k : ℝ) ≠ 0 := by linarith
      have h2 : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    refine ⟨hDiff, ?_⟩
    rw [hDiff]
    have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos (mul_pos hkPos (by linarith)) (mul_pos (by linarith) (by positivity))
  · -- Part 4 (Even squared gap)
    intro r hr k hk1 hkr
    have hT5 := concave_duality_breakdown_tradeoff_and_balanced_mean.2 (2 * r) (by omega)
    have hQ_k := (hSurv r (by omega)).2 k hk1 (by omega)
    have hB_k := hT5.2.2.2.2.1 k hk1 (by omega)
    dsimp only
    set d : ℝ := (r : ℝ) - (k : ℝ)
    have hdPos : 0 < d := by
      have : (k : ℝ) < (r : ℝ) := Nat.cast_lt.mpr (by omega)
      dsimp [d]; linarith
    have hdGe1 : 1 ≤ d := by
      have : (k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ r)
      dsimp [d]; linarith
    have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrd : (r : ℝ) - d = (k : ℝ) := by dsimp [d]; ring
    have hrk : (r : ℝ) + d = 2 * (r : ℝ) - (k : ℝ) := by dsimp [d]; ring
    rw [hQ_k, hB_k]
    simp only [hkr, ↓reduceIte]
    push_cast
    have hBpos : 0 ≤ (2 * (r : ℝ) - 2 * (k : ℝ)) / (2 * (r : ℝ) - (k : ℝ)) :=
      div_nonneg (by linarith [hdPos]) (by linarith [hdPos, hkPos])
    rw [max_eq_left hBpos]
    have hQargPos : 0 ≤ (((r : ℝ) - (k : ℝ)) * ((r : ℝ) + 1 - (k : ℝ))) /
        ((r : ℝ) * ((r : ℝ) + 1)) := by
      exact div_nonneg (mul_nonneg hdPos.le (by linarith [hdPos])) (by positivity)
    rw [Real.sq_sqrt hQargPos]
    have hDiff : ((2 * (r : ℝ) - 2 * (k : ℝ)) / (2 * (r : ℝ) - (k : ℝ))) ^ 2 -
        (((r : ℝ) - (k : ℝ)) * ((r : ℝ) + 1 - (k : ℝ))) / ((r : ℝ) * ((r : ℝ) + 1)) =
        (d * ((r : ℝ) - d) * ((3 * d - 1) * (r : ℝ) + d * (d + 1))) /
        (((r : ℝ) + d) ^ 2 * (r : ℝ) * ((r : ℝ) + 1)) := by
      have h1 : 2 * (r : ℝ) - (k : ℝ) ≠ 0 := by linarith
      have h3 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h4 : (r : ℝ) + 1 ≠ 0 := by positivity
      rw [hrk]
      field_simp [h1, h3, h4]
      dsimp [d]
      ring
    refine ⟨hDiff, ?_⟩
    rw [hDiff]
    have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hFactorPos : 0 < (3 * d - 1) * (r : ℝ) + d * (d + 1) := by nlinarith
    have hNumPos : 0 < d * ((r : ℝ) - d) * ((3 * d - 1) * (r : ℝ) + d * (d + 1)) := by
      rw [hrd]; exact mul_pos (mul_pos hdPos hkPos) hFactorPos
    exact div_pos hNumPos (by positivity)

/-! ### 4. Theorem 12: Half-Sample Breakdown Impossibility & Exact `√u` Sharpness -/

lemma selfDual_even_half_drop_eq_sqrt {r : ℕ} (hr : 1 ≤ r)
    {ψ : (Fin (2 * r) → ℝ) → ℝ}
    (hPos : IsPosMap ψ) (hSym : IsSymmetric ψ) (hHom : IsPosHomog ψ)
    (hDual : ∀ y : Fin (2 * r) → ℝ, IsPosVec y → ψ y * ψ (invVec y) = 1)
    {u : ℝ} (hu : 0 < u) :
    ψ (dropVec (2 * r) r u) = Real.sqrt u := by
  have hDropPos : IsPosVec (dropVec (2 * r) r u) := isPosVec_dropVec (by omega) hu
  have hInvEq : invVec (dropVec (2 * r) r u) =
      fun i => u⁻¹ * (dropVec (2 * r) r u ∘ Fin.revPerm) i := by
    ext i
    simp only [invVec, dropVec, Function.comp_apply, Fin.revPerm_apply]
    have hrev : (i.rev : ℕ) = 2 * r - 1 - (i : ℕ) := by have := Fin.val_rev i; omega
    have hilt : (i : ℕ) < 2 * r := i.isLt
    split_ifs with h1 h2 h2
    · omega
    · rw [inv_one, inv_mul_cancel₀ hu.ne']
    · rw [mul_one]
    · omega
  have hPsiInv : ψ (invVec (dropVec (2 * r) r u)) = u⁻¹ * ψ (dropVec (2 * r) r u) := by
    rw [hInvEq, hHom u⁻¹ _ (inv_pos.mpr hu) (isPosVec_comp_perm hDropPos Fin.revPerm),
      hSym Fin.revPerm _ hDropPos]
  have hEq1 := hDual (dropVec (2 * r) r u) hDropPos
  rw [hPsiInv] at hEq1
  have hSq : ψ (dropVec (2 * r) r u) ^ 2 = u := by
    have h := congrArg (fun x => u * x) hEq1
    have hL : u * (ψ (dropVec (2 * r) r u) * (u⁻¹ * ψ (dropVec (2 * r) r u))) =
        ψ (dropVec (2 * r) r u) ^ 2 := by
      field_simp [hu.ne']
    linarith
  rw [← Real.sqrt_sq (hPos _ hDropPos).le, hSq]

/-- Theorem 12 (`half_sample_breakdown_impossibility`, Half-Sample Breakdown Impossibility for Finite-Duality Aggregators). -/
theorem half_sample_breakdown_impossibility :
    (∀ (n k : ℕ), 2 ≤ n → n ≤ 2 * k → k ≤ n →
      ∀ ψ : (Fin n → ℝ) → ℝ,
        IsPosMap ψ → IsSymmetric ψ → IsPosHomog ψ → IsMonotoneOnPos ψ →
        (k ≤ n - 1 → dualityUpper ψ < ⊤ →
          ∀ u : ℝ, 0 < u → u < 1 →
            ψ (dropVec n k u) ≤ Real.sqrt (u * (dualityUpper ψ).toReal)) ∧
        (0 < survivalFactor ψ k →
          dualityUpper ψ = ⊤ ∧ dualDistortion ψ = ⊤)) ∧
    (∀ (r : ℕ), 1 ≤ r → ∀ u : ℝ, 0 < u → u < 1 →
      balancedDeviationMean (2 * r) (dropVec (2 * r) r u) = Real.sqrt u ∧
      centralElemSymQuot (2 * r) (dropVec (2 * r) r u) = Real.sqrt u) := by
  constructor
  · intro n k hn hk hkn ψ hPos hSym hHom hMono
    exact half_sample_impossibility_general hn hk hkn hPos hSym hHom hMono
  · intro r hr u hu0 hu1
    constructor
    · rw [balancedDeviationMean_dropVec_exact (by omega) hr (by omega) hu0 hu1]
      push_cast
      have hZero : 2 * (r : ℝ) - 2 * (r : ℝ) = 0 := by ring
      have hSub : 2 * (r : ℝ) - (r : ℝ) = (r : ℝ) := by ring
      rw [hZero, hSub, zero_pow (by norm_num), zero_add, zero_add]
      have hProd : 4 * (r : ℝ) * (r : ℝ) * u = (2 * (r : ℝ)) ^ 2 * u := by ring
      rw [hProd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        mul_div_cancel_left₀ _ (by positivity)]
    · have hQ := centralElemSymQuot_core_props (n := 2 * r) (by omega)
      exact selfDual_even_half_drop_eq_sqrt hr hQ.1.1.1 hQ.1.1.2.1 hQ.1.1.2.2.1 hQ.2.2.1 hu0

/-! ### 5. Supporting Definition 3 Scale Bound & Heterogeneous-Survivor Counterexample -/

/-- Definition 3 corrected scale bound: if `n - k` surviving peers have yields `≥ a > 0`, then
`ψ(y) ≥ a · c_k(ψ)`, hence `M_ψ(m) ≤ (1 / c_k(ψ)) · (1 / a)` when `c_k(ψ) > 0`. -/
theorem survivalFactor_scale_bound {n k : ℕ} (hkn : k ≤ n)
    {ψ : (Fin n → ℝ) → ℝ} (hPos : IsPosMap ψ) (hSym : IsSymmetric ψ)
    (hHom : IsPosHomog ψ) (hMono : IsMonotoneOnPos ψ)
    {y : Fin n → ℝ} (hy : IsPosVec y) {F : Finset (Fin n)} (hCardF : F.card = k)
    {a : ℝ} (ha : 0 < a) (hSurv : ∀ i, i ∉ F → a ≤ y i) :
    a * survivalFactor ψ k ≤ ψ y := by
  -- Permute F onto the last k coordinates J = {i | n - k ≤ i}
  set J : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => n - k ≤ (i : ℕ))
  have hCardJ : J.card = k := by
    have hEq : J = Finset.univ.image (fun i : Fin k => (⟨n - k + i.val, by omega⟩ : Fin n)) := by
      ext j
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj; exact ⟨⟨j.val - (n - k), by omega⟩, by ext; dsimp; omega⟩
      · rintro ⟨i, rfl⟩; dsimp; omega
    rw [hEq, Finset.card_image_of_injective]
    · simp
    · intro x y hxy; exact Fin.ext (by have := congrArg Fin.val hxy; dsimp at this; omega)
  -- Build permutation π sending J to F and Jᶜ to Fᶜ
  classical
  have heq1 : Fintype.card J = Fintype.card F := by simp [hCardF, hCardJ]
  have heq2 : Fintype.card (Finset.univ \ J : Finset (Fin n)) =
      Fintype.card (Finset.univ \ F : Finset (Fin n)) := by simp [hCardF, hCardJ]
  let e1 : J ≃ F := Fintype.equivOfCardEq heq1
  let e2 : (Finset.univ \ J : Finset (Fin n)) ≃ (Finset.univ \ F : Finset (Fin n)) :=
    Fintype.equivOfCardEq heq2
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun i =>
        if h : i ∈ J then (e1 ⟨i, h⟩).1
        else (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).1
      invFun := fun i =>
        if h : i ∈ F then (e1.symm ⟨i, h⟩).1
        else (e2.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).1
      left_inv := fun i => by
        by_cases h : i ∈ J
        · simp only [h, ↓reduceDIte, (e1 ⟨i, h⟩).2]
          exact congrArg Subtype.val (e1.symm_apply_apply ⟨i, h⟩)
        · have hNotF : (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).1 ∉ F :=
            (Finset.mem_sdiff.mp (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).2).2
          simp only [h, ↓reduceDIte, hNotF]
          exact congrArg Subtype.val
            (e2.symm_apply_apply ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)
      right_inv := fun i => by
        by_cases h : i ∈ F
        · simp only [h, ↓reduceDIte, (e1.symm ⟨i, h⟩).2]
          exact congrArg Subtype.val (e1.apply_symm_apply ⟨i, h⟩)
        · have hNotJ : (e2.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).1 ∉ J :=
            (Finset.mem_sdiff.mp (e2.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).2).2
          simp only [h, ↓reduceDIte, hNotJ]
          exact congrArg Subtype.val
            (e2.apply_symm_apply ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) }
  -- Minimum of all coordinates of y is positive
  by_cases hn0 : n = 0
  · subst hn0
    have hEq : y = fun i => a * dropVec 0 k 1 i := by ext i; exact Fin.elim0 i
    have hSurvLe := survivalFactor_le_of_pos hPos hkn zero_lt_one
    rw [hEq, hHom a _ ha (isPosVec_dropVec hkn zero_lt_one)]
    exact mul_le_mul_of_nonneg_left hSurvLe ha.le
  · have hUnivNe : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨iMin, _, hMin⟩ := Finset.exists_min_image Finset.univ y hUnivNe
    set ε₀ : ℝ := y iMin
    have hε₀Pos : 0 < ε₀ := hy iMin
    have hLe : ∀ i : Fin n, a * dropVec n k (ε₀ / a) i ≤ (y ∘ π) i := by
      intro i
      unfold dropVec
      split_ifs with hilt
      · rw [mul_one]
        have hiNotJ : i ∉ J := by
          intro h; have := (Finset.mem_filter.mp h).2; omega
        have hπNotF : π i ∉ F := by
          change (if h : i ∈ J then (e1 ⟨i, h⟩).1
            else (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).1) ∉ F
          simp only [hiNotJ, ↓reduceDIte]
          exact (Finset.mem_sdiff.mp (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiNotJ⟩⟩).2).2
        exact hSurv (π i) hπNotF
      · rw [mul_div_cancel₀ ε₀ ha.ne']
        exact hMin (π i) (Finset.mem_univ _)
    have h1 := hMono (fun i => a * dropVec n k (ε₀ / a) i) (y ∘ π)
      (isPosVec_const_mul ha (isPosVec_dropVec hkn (div_pos hε₀Pos ha)))
      (isPosVec_comp_perm hy π) hLe
    rw [hHom a _ ha (isPosVec_dropVec hkn (div_pos hε₀Pos ha)), hSym π y hy] at h1
    have h2 := survivalFactor_le_of_pos hPos hkn (div_pos hε₀Pos ha)
    exact le_trans (mul_le_mul_of_nonneg_left h2 ha.le) h1

/-- Definition 3 heterogeneous-survivor counterexample: on `Q_3^*` starting at `(1, 1/100, 1)`,
dropping peer `3` to `0` inflates `1 / Q_3^*` by `3434 / 67 > 2 = 1 / c_1(Q_3^*)`. -/
theorem def3_heterogeneous_survivor_counterexample :
    centralElemSymQuot 3 (![1, (1 / 100 : ℝ), 1] : Fin 3 → ℝ) /
      centralElemSymQuot 3 (![1, (1 / 100 : ℝ), 0] : Fin 3 → ℝ) = 3434 / 67 := by
  have he1 : ∀ y : Fin 3 → ℝ, elemSym 1 y = y 0 + y 1 + y 2 := by
    intro y; rw [elemSym_one, Fin.sum_univ_three]
  have he2 : ∀ y : Fin 3 → ℝ, elemSym 2 y = y 0 * y 1 + y 0 * y 2 + y 1 * y 2 := by
    intro y
    rw [elemSym_split_coord 1 y 0, elemSym_split_coord 1 (deleteCoord y 0) 0,
      elemSym_of_gt (by omega : 1 < 2), elemSym_one, elemSym_one, zero_add]
    simp [deleteCoord, Fin.sum_univ_two]
    ring
  have hden1 : elemSym 1 (![1, (1 / 100 : ℝ), 1] : Fin 3 → ℝ) ≠ 0 := by rw [he1]; norm_num
  have hden2 : elemSym 1 (![1, (1 / 100 : ℝ), 0] : Fin 3 → ℝ) ≠ 0 := by rw [he1]; norm_num
  rw [centralElemSymQuot_odd_eq (r := 1) hden1, centralElemSymQuot_odd_eq (r := 1) hden2]
  unfold elemSymQuot
  rw [Nat.add_sub_cancel, he2, he2, he1, he1]
  norm_num

end DualityConcavityMultipleAggregators
