/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DualityConcavityMultipleAggregators.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Companion Axiomatic Propositions (`DualityConcavityMultipleAggregators.CompanionAxioms`)

Pure-kernel proofs of:
- Companion Proposition 16 (`variadic_pair_merge_envelope_and_breakdown`): merge-invariance envelope
  `ρ^{±(n - 1)} (∑ V_i / ∑ X_i)`, sharpness, uniqueness at `ρ = 1`, and 1-peer replacement
  breakdown for variadic pair aggregators.
- Companion Proposition 17 (`mm_tau_enterprise_multiple_uniqueness_and_gap`): axiomatic uniqueness
  and existence of the Modigliani-Miller(`τ`) perpetual-debt tax-shield enterprise multiple `Φ_τ`
  and its deterministic gap `Φ_0 - Φ_τ = τ (∑ D_i / ∑ X_i)` against the gross equity-plus-debt
  multiple `Φ_0`.
-/

@[expose] public section

namespace DualityConcavityMultipleAggregators

open scoped Topology

/-! ### Helper Lemmas for Pair Merging (Companion Proposition 16) -/

lemma isPosPairVec_mergeLastTwoPairs {k : ℕ} {xs : Fin (k + 2) → ℝ × ℝ}
    (hxs : IsPosPairVec xs) : IsPosPairVec (mergeLastTwoPairs xs) := by
  intro i
  unfold mergeLastTwoPairs
  split_ifs with h
  · exact hxs ⟨i.val, by omega⟩
  · exact ⟨add_pos (hxs ⟨k, by omega⟩).1 (hxs ⟨k + 1, by omega⟩).1,
      add_pos (hxs ⟨k, by omega⟩).2 (hxs ⟨k + 1, by omega⟩).2⟩

lemma sum_fst_mergeLastTwoPairs {k : ℕ} (xs : Fin (k + 2) → ℝ × ℝ) :
    (∑ i : Fin (k + 1), (mergeLastTwoPairs xs i).1) = ∑ i : Fin (k + 2), (xs i).1 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin k, (mergeLastTwoPairs xs i.castSucc).1 = (xs i.castSucc.castSucc).1 := by
    intro i
    simp [mergeLastTwoPairs, i.isLt]
    rfl
  have h2 : (mergeLastTwoPairs xs (Fin.last k)).1 =
      (xs (Fin.last k).castSucc).1 + (xs (Fin.last (k + 1))).1 := by
    simp [mergeLastTwoPairs, Fin.last]
  rw [Finset.sum_congr rfl fun i _ => h1 i, h2, add_assoc]

lemma sum_snd_mergeLastTwoPairs {k : ℕ} (xs : Fin (k + 2) → ℝ × ℝ) :
    (∑ i : Fin (k + 1), (mergeLastTwoPairs xs i).2) = ∑ i : Fin (k + 2), (xs i).2 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin k, (mergeLastTwoPairs xs i.castSucc).2 = (xs i.castSucc.castSucc).2 := by
    intro i
    simp [mergeLastTwoPairs, i.isLt]
    rfl
  have h2 : (mergeLastTwoPairs xs (Fin.last k)).2 =
      (xs (Fin.last k).castSucc).2 + (xs (Fin.last (k + 1))).2 := by
    simp [mergeLastTwoPairs, Fin.last]
  rw [Finset.sum_congr rfl fun i _ => h1 i, h2, add_assoc]

lemma variadic_pair_envelope_succ {ρ : ℝ} (hρ : 1 ≤ ρ)
    (F : (n : ℕ) → (Fin n → ℝ × ℝ) → ℝ)
    (hCal : ∀ V X : ℝ, 0 < V → 0 < X → F 1 (fun _ => (V, X)) = V / X)
    (hMerge : ∀ (k : ℕ) (xs : Fin (k + 2) → ℝ × ℝ), IsPosPairVec xs →
      ρ⁻¹ * F (k + 1) (mergeLastTwoPairs xs) ≤ F (k + 2) xs ∧
      F (k + 2) xs ≤ ρ * F (k + 1) (mergeLastTwoPairs xs)) :
    ∀ (m : ℕ) (xs : Fin (m + 1) → ℝ × ℝ), IsPosPairVec xs →
      ρ⁻¹ ^ m * ((∑ i, (xs i).1) / (∑ i, (xs i).2)) ≤ F (m + 1) xs ∧
      F (m + 1) xs ≤ ρ ^ m * ((∑ i, (xs i).1) / (∑ i, (xs i).2)) := by
  intro m
  induction m with
  | zero =>
    intro xs hxs
    have hEq : xs = fun _ : Fin 1 => ((xs 0).1, (xs 0).2) := by
      ext i
      · fin_cases i; rfl
      · fin_cases i; rfl
    have hF : F 1 xs = (xs 0).1 / (xs 0).2 := by
      rw [hEq]
      exact hCal (xs 0).1 (xs 0).2 (hxs 0).1 (hxs 0).2
    simp [hF]
  | succ m ih =>
    intro xs hxs
    have hρpos : 0 < ρ := by linarith
    have hρinv : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρpos.le
    have hIH := ih (mergeLastTwoPairs xs) (isPosPairVec_mergeLastTwoPairs hxs)
    rw [sum_fst_mergeLastTwoPairs, sum_snd_mergeLastTwoPairs] at hIH
    have hStep := hMerge m xs hxs
    constructor
    · calc ρ⁻¹ ^ (m + 1) * ((∑ i, (xs i).1) / (∑ i, (xs i).2))
          = ρ⁻¹ * (ρ⁻¹ ^ m * ((∑ i, (xs i).1) / (∑ i, (xs i).2))) := by
              rw [pow_succ']; ring
        _ ≤ ρ⁻¹ * F (m + 1) (mergeLastTwoPairs xs) :=
              mul_le_mul_of_nonneg_left hIH.1 hρinv
        _ ≤ F (m + 2) xs := hStep.1
    · calc F (m + 2) xs
          ≤ ρ * F (m + 1) (mergeLastTwoPairs xs) := hStep.2
        _ ≤ ρ * (ρ ^ m * ((∑ i, (xs i).1) / (∑ i, (xs i).2))) :=
              mul_le_mul_of_nonneg_left hIH.2 hρpos.le
        _ = ρ ^ (m + 1) * ((∑ i, (xs i).1) / (∑ i, (xs i).2)) := by
              rw [pow_succ']; ring

/-- Companion Proposition 16 (`variadic_pair_merge_envelope_and_breakdown`, Merge-Invariance vs. 1-Peer Breakdown for Variadic Pair Aggregators). -/
theorem variadic_pair_merge_envelope_and_breakdown :
    (∀ (ρ : ℝ), 1 ≤ ρ → ∀ F : (n : ℕ) → (Fin n → ℝ × ℝ) → ℝ,
      (∀ V X : ℝ, 0 < V → 0 < X → F 1 (fun _ => (V, X)) = V / X) →
      (∀ (k : ℕ) (xs : Fin (k + 2) → ℝ × ℝ), IsPosPairVec xs →
        ρ⁻¹ * F (k + 1) (mergeLastTwoPairs xs) ≤ F (k + 2) xs ∧
        F (k + 2) xs ≤ ρ * F (k + 1) (mergeLastTwoPairs xs)) →
      (∀ (n : ℕ), 1 ≤ n → ∀ xs : Fin n → ℝ × ℝ, IsPosPairVec xs →
        ρ⁻¹ ^ (n - 1) * ((∑ i, (xs i).1) / (∑ i, (xs i).2)) ≤ F n xs ∧
        F n xs ≤ ρ ^ (n - 1) * ((∑ i, (xs i).1) / (∑ i, (xs i).2))) ∧
      (ρ = 1 → ∀ (n : ℕ), 1 ≤ n → ∀ xs : Fin n → ℝ × ℝ, IsPosPairVec xs →
        F n xs = (∑ i, (xs i).1) / (∑ i, (xs i).2)) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (xs : Fin n → ℝ × ℝ), IsPosPairVec xs → ∀ i : Fin n,
        Filter.Tendsto (fun V : ℝ => F n (Function.update xs i (V, (xs i).2)))
          Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun X : ℝ => F n (Function.update xs i ((xs i).1, X)))
          Filter.atTop (𝓝 0))) ∧
    (∀ (ρ : ℝ), 1 ≤ ρ →
      let Fplus : (n : ℕ) → (Fin n → ℝ × ℝ) → ℝ :=
        fun n xs => ρ ^ (n - 1) * ((∑ i, (xs i).1) / (∑ i, (xs i).2))
      let Fminus : (n : ℕ) → (Fin n → ℝ × ℝ) → ℝ :=
        fun n xs => ρ⁻¹ ^ (n - 1) * ((∑ i, (xs i).1) / (∑ i, (xs i).2))
      (∀ V X : ℝ, 0 < V → 0 < X → Fplus 1 (fun _ => (V, X)) = V / X) ∧
      (∀ (k : ℕ) (xs : Fin (k + 2) → ℝ × ℝ), IsPosPairVec xs →
        ρ⁻¹ * Fplus (k + 1) (mergeLastTwoPairs xs) ≤ Fplus (k + 2) xs ∧
        Fplus (k + 2) xs ≤ ρ * Fplus (k + 1) (mergeLastTwoPairs xs)) ∧
      (∀ V X : ℝ, 0 < V → 0 < X → Fminus 1 (fun _ => (V, X)) = V / X) ∧
      (∀ (k : ℕ) (xs : Fin (k + 2) → ℝ × ℝ), IsPosPairVec xs →
        ρ⁻¹ * Fminus (k + 1) (mergeLastTwoPairs xs) ≤ Fminus (k + 2) xs ∧
        Fminus (k + 2) xs ≤ ρ * Fminus (k + 1) (mergeLastTwoPairs xs))) := by
  constructor
  · intro ρ hρ F hCal hMerge
    have hEnv : ∀ (n : ℕ), 1 ≤ n → ∀ xs : Fin n → ℝ × ℝ, IsPosPairVec xs →
        ρ⁻¹ ^ (n - 1) * ((∑ i, (xs i).1) / (∑ i, (xs i).2)) ≤ F n xs ∧
        F n xs ≤ ρ ^ (n - 1) * ((∑ i, (xs i).1) / (∑ i, (xs i).2)) := by
      intro n hn
      cases n with
      | zero => omega
      | succ m =>
        simpa using variadic_pair_envelope_succ hρ F hCal hMerge m
    refine ⟨hEnv, ?_, ?_⟩
    · intro hρ1 n hn xs hxs
      have h := hEnv n hn xs hxs
      subst hρ1
      simp only [inv_one, one_pow, one_mul] at h
      exact le_antisymm h.2 h.1
    · intro n hn xs hxs i
      have hρpos : 0 < ρ := by linarith
      have hSXpos : 0 < ∑ j : Fin n, (xs j).2 :=
        Finset.sum_pos (fun j _ => (hxs j).2) ⟨i, Finset.mem_univ i⟩
      have hSVpos : 0 < ∑ j : Fin n, (xs j).1 :=
        Finset.sum_pos (fun j _ => (hxs j).1) ⟨i, Finset.mem_univ i⟩
      constructor
      · -- V_i -> +infty drives F_n -> +infty
        have hLowerPos : 0 < ρ⁻¹ ^ (n - 1) / (∑ j : Fin n, (xs j).2) := by positivity
        have hLin : Filter.Tendsto (fun V : ℝ => (ρ⁻¹ ^ (n - 1) / (∑ j : Fin n, (xs j).2)) * V)
            Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop hLowerPos Filter.tendsto_id
        refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hLin
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with V hV
        have hUpdPos : IsPosPairVec (Function.update xs i (V, (xs i).2)) := by
          intro j
          by_cases hj : j = i
          · subst hj; simpa using And.intro hV (hxs j).2
          · simpa [Function.update_of_ne hj] using hxs j
        have hBnd := (hEnv n hn _ hUpdPos).1
        have hSumSnd : (∑ j : Fin n, (Function.update xs i (V, (xs i).2) j).2) =
            ∑ j : Fin n, (xs j).2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        have hSumFst : V ≤ ∑ j : Fin n, (Function.update xs i (V, (xs i).2) j).1 := by
          have hMem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
          have hSingle : (Function.update xs i (V, (xs i).2) i).1 ≤
              ∑ j : Fin n, (Function.update xs i (V, (xs i).2) j).1 :=
            Finset.single_le_sum (fun j _ => (hUpdPos j).1.le) hMem
          simpa using hSingle
        rw [hSumSnd] at hBnd
        calc (ρ⁻¹ ^ (n - 1) / ∑ j : Fin n, (xs j).2) * V
            = ρ⁻¹ ^ (n - 1) * (V / ∑ j : Fin n, (xs j).2) := by ring
          _ ≤ ρ⁻¹ ^ (n - 1) * ((∑ j : Fin n, (Function.update xs i (V, (xs i).2) j).1) /
                ∑ j : Fin n, (xs j).2) := by
              gcongr
          _ ≤ F n (Function.update xs i (V, (xs i).2)) := hBnd
      · -- X_i -> +infty drives F_n -> 0
        have hConst : Filter.Tendsto (fun X : ℝ => (ρ ^ (n - 1) * ∑ j : Fin n, (xs j).1) * X⁻¹)
            Filter.atTop (𝓝 0) := by
          simpa using tendsto_inv_atTop_zero.const_mul (ρ ^ (n - 1) * ∑ j : Fin n, (xs j).1)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hConst ?_ ?_
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
          have hUpdPos : IsPosPairVec (Function.update xs i ((xs i).1, X)) := by
            intro j
            by_cases hj : j = i
            · subst hj; simpa using And.intro (hxs j).1 hX
            · simpa [Function.update_of_ne hj] using hxs j
          have hBnd := (hEnv n hn _ hUpdPos).1
          have hPos1 : 0 ≤ ∑ j : Fin n, (Function.update xs i ((xs i).1, X) j).1 :=
            Finset.sum_nonneg fun j _ => (hUpdPos j).1.le
          have hPos2 : 0 ≤ ∑ j : Fin n, (Function.update xs i ((xs i).1, X) j).2 :=
            Finset.sum_nonneg fun j _ => (hUpdPos j).2.le
          exact le_trans (by positivity) hBnd
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
          have hUpdPos : IsPosPairVec (Function.update xs i ((xs i).1, X)) := by
            intro j
            by_cases hj : j = i
            · subst hj; simpa using And.intro (hxs j).1 hX
            · simpa [Function.update_of_ne hj] using hxs j
          have hBnd := (hEnv n hn _ hUpdPos).2
          have hSumFst : (∑ j : Fin n, (Function.update xs i ((xs i).1, X) j).1) =
              ∑ j : Fin n, (xs j).1 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j = i
            · subst hj; simp
            · simp [Function.update_of_ne hj]
          have hSumSnd : X ≤ ∑ j : Fin n, (Function.update xs i ((xs i).1, X) j).2 := by
            have hSingle : (Function.update xs i ((xs i).1, X) i).2 ≤
                ∑ j : Fin n, (Function.update xs i ((xs i).1, X) j).2 :=
              Finset.single_le_sum (fun j _ => (hUpdPos j).2.le) (Finset.mem_univ i)
            simpa using hSingle
          rw [hSumFst] at hBnd
          calc F n (Function.update xs i ((xs i).1, X))
              ≤ ρ ^ (n - 1) * ((∑ j : Fin n, (xs j).1) /
                  ∑ j : Fin n, (Function.update xs i ((xs i).1, X) j).2) := hBnd
            _ ≤ ρ ^ (n - 1) * ((∑ j : Fin n, (xs j).1) / X) := by
                gcongr
            _ = (ρ ^ (n - 1) * ∑ j : Fin n, (xs j).1) * X⁻¹ := by
                rw [div_eq_mul_inv]; ring
  · intro ρ hρ
    have hρpos : 0 < ρ := by linarith
    have hρinv_le : ρ⁻¹ ≤ ρ := by
      have h1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro V X _ _
      simp
    · intro k xs hxs
      have hRpos : 0 ≤ (∑ i : Fin (k + 2), (xs i).1) / (∑ i : Fin (k + 2), (xs i).2) := by
        have h1 : 0 ≤ ∑ i : Fin (k + 2), (xs i).1 := Finset.sum_nonneg fun i _ => (hxs i).1.le
        have h2 : 0 ≤ ∑ i : Fin (k + 2), (xs i).2 := Finset.sum_nonneg fun i _ => (hxs i).2.le
        exact div_nonneg h1 h2
      have hk21 : k + 2 - 1 = k + 1 := by omega
      simp only [Nat.add_sub_cancel, hk21, sum_fst_mergeLastTwoPairs, sum_snd_mergeLastTwoPairs]
      constructor
      · rw [pow_succ', ← mul_assoc]
        have hPow : 0 ≤ ρ ^ k := by positivity
        nlinarith [mul_nonneg hPow hRpos]
      · rw [pow_succ', mul_assoc]
    · intro V X _ _
      simp
    · intro k xs hxs
      have hRpos : 0 ≤ (∑ i : Fin (k + 2), (xs i).1) / (∑ i : Fin (k + 2), (xs i).2) := by
        have h1 : 0 ≤ ∑ i : Fin (k + 2), (xs i).1 := Finset.sum_nonneg fun i _ => (hxs i).1.le
        have h2 : 0 ≤ ∑ i : Fin (k + 2), (xs i).2 := Finset.sum_nonneg fun i _ => (hxs i).2.le
        exact div_nonneg h1 h2
      have hk21 : k + 2 - 1 = k + 1 := by omega
      simp only [Nat.add_sub_cancel, hk21, sum_fst_mergeLastTwoPairs, sum_snd_mergeLastTwoPairs]
      constructor
      · rw [pow_succ', mul_assoc]
      · rw [pow_succ', ← mul_assoc]
        have hPow : 0 ≤ ρ⁻¹ ^ k := by positivity
        nlinarith [mul_nonneg hPow hRpos]

/-! ### Helper Lemmas for Triple Merging (Companion Proposition 17) -/

lemma isAdmissible_mergeLastTwoTriples {k : ℕ} {xs : Fin (k + 2) → ℝ × ℝ × ℝ}
    (hxs : ∀ i, IsAdmissibleTriple (xs i)) :
    ∀ i, IsAdmissibleTriple (mergeLastTwoTriples xs i) := by
  intro i
  unfold mergeLastTwoTriples
  split_ifs with h
  · exact hxs ⟨i.val, by omega⟩
  · exact ⟨add_pos (hxs ⟨k, by omega⟩).1 (hxs ⟨k + 1, by omega⟩).1,
      add_nonneg (hxs ⟨k, by omega⟩).2.1 (hxs ⟨k + 1, by omega⟩).2.1,
      add_pos (hxs ⟨k, by omega⟩).2.2 (hxs ⟨k + 1, by omega⟩).2.2⟩

lemma sum_equity_mergeLastTwoTriples {k : ℕ} (xs : Fin (k + 2) → ℝ × ℝ × ℝ) :
    (∑ i : Fin (k + 1), (mergeLastTwoTriples xs i).1) = ∑ i : Fin (k + 2), (xs i).1 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin k, (mergeLastTwoTriples xs i.castSucc).1 = (xs i.castSucc.castSucc).1 := by
    intro i; simp [mergeLastTwoTriples, i.isLt]; rfl
  have h2 : (mergeLastTwoTriples xs (Fin.last k)).1 =
      (xs (Fin.last k).castSucc).1 + (xs (Fin.last (k + 1))).1 := by
    simp [mergeLastTwoTriples, Fin.last]
  rw [Finset.sum_congr rfl fun i _ => h1 i, h2, add_assoc]

lemma sum_debt_mergeLastTwoTriples {k : ℕ} (xs : Fin (k + 2) → ℝ × ℝ × ℝ) :
    (∑ i : Fin (k + 1), (mergeLastTwoTriples xs i).2.1) = ∑ i : Fin (k + 2), (xs i).2.1 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin k,
      (mergeLastTwoTriples xs i.castSucc).2.1 = (xs i.castSucc.castSucc).2.1 := by
    intro i; simp [mergeLastTwoTriples, i.isLt]; rfl
  have h2 : (mergeLastTwoTriples xs (Fin.last k)).2.1 =
      (xs (Fin.last k).castSucc).2.1 + (xs (Fin.last (k + 1))).2.1 := by
    simp [mergeLastTwoTriples, Fin.last]
  rw [Finset.sum_congr rfl fun i _ => h1 i, h2, add_assoc]

lemma sum_earnings_mergeLastTwoTriples {k : ℕ} (xs : Fin (k + 2) → ℝ × ℝ × ℝ) :
    (∑ i : Fin (k + 1), (mergeLastTwoTriples xs i).2.2) = ∑ i : Fin (k + 2), (xs i).2.2 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin k,
      (mergeLastTwoTriples xs i.castSucc).2.2 = (xs i.castSucc.castSucc).2.2 := by
    intro i; simp [mergeLastTwoTriples, i.isLt]; rfl
  have h2 : (mergeLastTwoTriples xs (Fin.last k)).2.2 =
      (xs (Fin.last k).castSucc).2.2 + (xs (Fin.last (k + 1))).2.2 := by
    simp [mergeLastTwoTriples, Fin.last]
  rw [Finset.sum_congr rfl fun i _ => h1 i, h2, add_assoc]

lemma merge_collapse_triples (G : (n : ℕ) → (Fin n → ℝ × ℝ × ℝ) → ℝ)
    (hMerge : ∀ (k : ℕ) (xs : Fin (k + 2) → ℝ × ℝ × ℝ), (∀ i, IsAdmissibleTriple (xs i)) →
      G (k + 2) xs = G (k + 1) (mergeLastTwoTriples xs)) :
    ∀ (m : ℕ) (xs : Fin (m + 1) → ℝ × ℝ × ℝ), (∀ i, IsAdmissibleTriple (xs i)) →
      G (m + 1) xs = G 1 (fun _ =>
        (∑ i, (xs i).1, ∑ i, (xs i).2.1, ∑ i, (xs i).2.2)) := by
  intro m
  induction m with
  | zero =>
    intro xs _
    congr 1
    ext i
    · fin_cases i; simp
    · fin_cases i; simp
    · fin_cases i; simp
  | succ m ih =>
    intro xs hxs
    rw [hMerge m xs hxs, ih (mergeLastTwoTriples xs) (isAdmissible_mergeLastTwoTriples hxs),
      sum_equity_mergeLastTwoTriples, sum_debt_mergeLastTwoTriples,
      sum_earnings_mergeLastTwoTriples]

/-- Companion Proposition 17 (`mm_tau_enterprise_multiple_uniqueness_and_gap`, Axiomatic MM(`τ`) Perpetual-Debt Tax-Shield Enterprise Multiple). -/
theorem mm_tau_enterprise_multiple_uniqueness_and_gap {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    (∀ G : (n : ℕ) → (Fin n → ℝ × ℝ × ℝ) → ℝ,
      (∀ P X : ℝ, 0 < P → 0 < X → G 1 (fun _ => (P, 0, X)) = P / X) →
      (∀ (k : ℕ) (xs : Fin (k + 2) → ℝ × ℝ × ℝ), (∀ i, IsAdmissibleTriple (xs i)) →
        G (k + 2) xs = G (k + 1) (mergeLastTwoTriples xs)) →
      (∀ P D P' D' X : ℝ, 0 < P → 0 ≤ D → 0 < P' → 0 ≤ D' → 0 < X →
        P' + (1 - τ) * D' = P + (1 - τ) * D →
        G 1 (fun _ => (P', D', X)) = G 1 (fun _ => (P, D, X))) →
      ∀ (n : ℕ), 1 ≤ n → ∀ xs : Fin n → ℝ × ℝ × ℝ, (∀ i, IsAdmissibleTriple (xs i)) →
        G n xs = mmTaxMultiple τ xs) ∧
    (∀ P X : ℝ, 0 < P → 0 < X → mmTaxMultiple τ (fun _ : Fin 1 => (P, 0, X)) = P / X) ∧
    (∀ (k : ℕ) (xs : Fin (k + 2) → ℝ × ℝ × ℝ), (∀ i, IsAdmissibleTriple (xs i)) →
      mmTaxMultiple τ xs = mmTaxMultiple τ (mergeLastTwoTriples xs)) ∧
    (∀ (n : ℕ) (xs : Fin n → ℝ × ℝ × ℝ) (i : Fin n) (P' D' : ℝ),
      (∀ j, IsAdmissibleTriple (xs j)) → 0 < P' → 0 ≤ D' →
      P' + (1 - τ) * D' = (xs i).1 + (1 - τ) * (xs i).2.1 →
      mmTaxMultiple τ (Function.update xs i (P', D', (xs i).2.2)) = mmTaxMultiple τ xs) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ xs : Fin n → ℝ × ℝ × ℝ, (∀ i, IsAdmissibleTriple (xs i)) →
      mmTaxMultiple 0 xs - mmTaxMultiple τ xs =
        τ * ((∑ i, (xs i).2.1) / (∑ i, (xs i).2.2)) ∧
      0 ≤ mmTaxMultiple 0 xs - mmTaxMultiple τ xs ∧
      (0 < τ → 0 < ∑ i, (xs i).2.1 → 0 < mmTaxMultiple 0 xs - mmTaxMultiple τ xs)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G hCal hMerge hRecap n hn xs hxs
    cases n with
    | zero => omega
    | succ m =>
      rw [merge_collapse_triples G hMerge m xs hxs]
      set P : ℝ := ∑ i : Fin (m + 1), (xs i).1
      set D : ℝ := ∑ i : Fin (m + 1), (xs i).2.1
      set X : ℝ := ∑ i : Fin (m + 1), (xs i).2.2
      have hP : 0 < P := Finset.sum_pos (fun i _ => (hxs i).1) ⟨0, Finset.mem_univ 0⟩
      have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ => (hxs i).2.1)
      have hX : 0 < X := Finset.sum_pos (fun i _ => (hxs i).2.2) ⟨0, Finset.mem_univ 0⟩
      have h1τ : 0 < 1 - τ := by linarith
      have hU : 0 < P + (1 - τ) * D := by nlinarith
      have hEq := hRecap P D (P + (1 - τ) * D) 0 X hP hD hU le_rfl hX (by ring)
      rw [← hEq, hCal (P + (1 - τ) * D) X hU hX]
      unfold mmTaxMultiple
      have hNum : (∑ i : Fin (m + 1), ((xs i).1 + (1 - τ) * (xs i).2.1)) = P + (1 - τ) * D := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hNum]
  · intro P X _ _
    simp [mmTaxMultiple]
  · intro k xs _
    unfold mmTaxMultiple
    have hNum :
        (∑ i : Fin (k + 1), ((mergeLastTwoTriples xs i).1 + (1 - τ) * (mergeLastTwoTriples xs i).2.1)) =
        ∑ i : Fin (k + 2), ((xs i).1 + (1 - τ) * (xs i).2.1) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_equity_mergeLastTwoTriples,
        sum_debt_mergeLastTwoTriples, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hNum, sum_earnings_mergeLastTwoTriples]
  · intro n xs i P' D' _ _ _ hInv
    unfold mmTaxMultiple
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simpa using hInv
      · simp [Function.update_of_ne hj]
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
  · intro n hn xs hxs
    cases n with
    | zero => omega
    | succ m =>
      have hXpos : 0 < ∑ i : Fin (m + 1), (xs i).2.2 :=
        Finset.sum_pos (fun i _ => (hxs i).2.2) ⟨0, Finset.mem_univ 0⟩
      have hDnonneg : 0 ≤ ∑ i : Fin (m + 1), (xs i).2.1 :=
        Finset.sum_nonneg (fun i _ => (hxs i).2.1)
      have hGap : mmTaxMultiple 0 xs - mmTaxMultiple τ xs =
          τ * ((∑ i, (xs i).2.1) / (∑ i, (xs i).2.2)) := by
        unfold mmTaxMultiple
        rw [← sub_div]
        have hSub : (∑ i : Fin (m + 1), ((xs i).1 + (1 - 0) * (xs i).2.1)) -
            (∑ i : Fin (m + 1), ((xs i).1 + (1 - τ) * (xs i).2.1)) =
            τ * ∑ i : Fin (m + 1), (xs i).2.1 := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hSub, mul_div_assoc]
      refine ⟨hGap, ?_, ?_⟩
      · rw [hGap]; positivity
      · intro hτpos hDpos
        rw [hGap]
        positivity

end DualityConcavityMultipleAggregators
