/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Basic

/-!
# Palomar Challenge: Yield-Multiple Duality Impossibility, L-Estimator Parity Dichotomy, and Breakdown-Optimal Concave Peer-Multiple Aggregators

Definitions verbatim as in `DualityConcavityMultipleAggregators/Defs.lean`; 11 compared
declarations (8 core theorems, 1 classical background lemma, and 2 companion axiomatic
propositions) matched by `Solution.lean` via `comparator.json`.
-/

@[expose] public section

namespace DualityConcavityMultipleAggregators

open scoped ENNReal Topology

/-! ### 1. Positive / Nonnegative Vectors and Aggregator Axioms -/

/-- Entrywise strictly positive vector `y ∈ ℝ_{>0}^n`. -/
def IsPosVec {n : ℕ} (y : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 < y i

/-- Entrywise nonnegative vector `y ∈ ℝ_{≥0}^n`. -/
def IsNonnegVec {n : ℕ} (y : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 ≤ y i

/-- Coordinatewise reciprocal vector `y⁻¹ = (y_1⁻¹, ..., y_n⁻¹)`. -/
noncomputable def invVec {n : ℕ} (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (y i)⁻¹

/-- Constant all-ones vector `1_n = (1, ..., 1)`. -/
def onesVec (n : ℕ) : Fin n → ℝ :=
  fun _ => 1

/-- Positive map: sends every entrywise positive vector to a strictly positive real. -/
def IsPosMap {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ y : Fin n → ℝ, IsPosVec y → 0 < ψ y

/-- Axiom (S) Symmetry: invariant under every coordinate permutation on `ℝ_{>0}^n`. -/
def IsSymmetric {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (y : Fin n → ℝ), IsPosVec y → ψ (y ∘ π) = ψ y

/-- Axiom (H) Positive homogeneity of degree `1` on `ℝ_{>0}^n`. -/
def IsPosHomog {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (c : ℝ) (y : Fin n → ℝ), 0 < c → IsPosVec y → ψ (fun i => c * y i) = c * ψ y

/-- Axiom (M) Coordinatewise monotonicity on `ℝ_{>0}^n`. -/
def IsMonotoneOnPos {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ y z : Fin n → ℝ, IsPosVec y → IsPosVec z → (∀ i, y i ≤ z i) → ψ y ≤ ψ z

/-- Strict coordinatewise monotonicity on `ℝ_{>0}^n`. -/
def IsStrictMonoCoordOnPos {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ y z : Fin n → ℝ, IsPosVec y → IsPosVec z → (∀ i, y i ≤ z i) → (∃ i, y i < z i) → ψ y < ψ z

/-- Axiom (N) Normalization: `ψ(1_n) = 1`. -/
def IsNormalized {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) : Prop :=
  ψ (onesVec n) = 1

/-- Axiom (C) Concavity on `ℝ_{>0}^n`. -/
def IsConcaveOnPos {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (θ : ℝ) (u v : Fin n → ℝ), 0 ≤ θ → θ ≤ 1 → IsPosVec u → IsPosVec v →
    θ * ψ u + (1 - θ) * ψ v ≤ ψ (fun i => θ * u i + (1 - θ) * v i)

/-- Superadditivity on `ℝ_{>0}^n` (equivalent to concavity under (H)). -/
def IsSuperadditiveOnPos {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ u v : Fin n → ℝ, IsPosVec u → IsPosVec v → ψ u + ψ v ≤ ψ (fun i => u i + v i)

/-- Yield aggregator: positive map satisfying (S), (H), (M), and (N). -/
def IsYieldAggregator {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) : Prop :=
  IsPosMap ψ ∧ IsSymmetric ψ ∧ IsPosHomog ψ ∧ IsMonotoneOnPos ψ ∧ IsNormalized ψ

/-- Concave yield aggregator: yield aggregator additionally satisfying (C). -/
def IsConcaveYieldAggregator {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) : Prop :=
  IsYieldAggregator ψ ∧ IsConcaveOnPos ψ

/-! ### 2. Reciprocal Multiple Aggregator, Duality Distortion, and Survival Factor -/

/-- Reciprocal multiple aggregator `M_ψ(m) = 1 / ψ(m⁻¹)`. -/
noncomputable def recipMultipleAgg {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) (m : Fin n → ℝ) : ℝ :=
  (ψ (invVec m))⁻¹

/-- Upper duality factor `D_+(ψ) = sup_{y ∈ ℝ_{>0}^n} ψ(y) ψ(y⁻¹)` in `[0, ∞]`. -/
noncomputable def dualityUpper {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (y : Fin n → ℝ) (_ : IsPosVec y), ENNReal.ofReal (ψ y * ψ (invVec y))

/-- Lower duality factor `D_-(ψ) = sup_{y ∈ ℝ_{>0}^n} (ψ(y) ψ(y⁻¹))⁻¹` in `[0, ∞]`. -/
noncomputable def dualityLower {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (y : Fin n → ℝ) (_ : IsPosVec y), ENNReal.ofReal ((ψ y * ψ (invVec y))⁻¹)

/-- Yield-Multiple Duality Distortion `Δ_dual(ψ) = max(D_+(ψ), D_-(ψ))` in `[0, ∞]`. -/
noncomputable def dualDistortion {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  max (dualityUpper ψ) (dualityLower ψ)

/-- Baseline vector `(1_{n - k}, ε · 1_k)` with `n - k` ones followed by `k` copies of `ε`. -/
def dropVec (n k : ℕ) (ε : ℝ) : Fin n → ℝ :=
  fun i => if (i : ℕ) < n - k then 1 else ε

/-- `k`-peer zero-earnings survival factor `c_k(ψ) = inf_{ε > 0} ψ(1_{n - k}, ε · 1_k)`. -/
noncomputable def survivalFactor {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) (k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ ε : ℝ, 0 < ε ∧ r = ψ (dropVec n k ε)}

/-! ### 3. Order Statistics, L-Estimators (OWA), Lower-Tail CVaR, and Geometric-CVaR -/

/-- `j`-th nondecreasing order statistic `y_{(j)}` (`0`-indexed, `j : Fin n`). -/
noncomputable def orderStat {n : ℕ} (y : Fin n → ℝ) (j : Fin n) : ℝ :=
  y (Tuple.sort y j)

/-- Probability simplex `Δ_{n - 1} = {w ∈ ℝ_{≥0}^n : ∑ w_j = 1}`. -/
def IsProbSimplex {n : ℕ} (w : Fin n → ℝ) : Prop :=
  (∀ j : Fin n, 0 ≤ w j) ∧ (∑ j : Fin n, w j) = 1

/-- Largest `1`-based index `s ∈ {1, ..., n}` with strictly positive weight `w_j > 0`
(evaluates to `0` if no weight is positive). -/
noncomputable def maxSupportOne {n : ℕ} (w : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => 0 < w j)).sup (fun j => (j : ℕ) + 1)

/-- L-estimator / Ordered Weighted Average `ψ_w(y) = ∑_j w_j y_{(j)}`. -/
noncomputable def lEstimator {n : ℕ} (w : Fin n → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, w j * orderStat y j

/-- Weight vector of the lower-`m` tail average `C_m`: `1/m` on the first `m` coordinates, `0`
thereafter. -/
noncomputable def cvarWeights (n m : ℕ) : Fin n → ℝ :=
  fun j => if (j : ℕ) < m then (m : ℝ)⁻¹ else 0

/-- Lower-`m` tail average `C_m(y) = CVaR_{m/n}(y) = (1/m) ∑_{j < m} y_{(j)}`. -/
noncomputable def cvar (n m : ℕ) (y : Fin n → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < m), orderStat y j

/-- Even-`n` Geometric-CVaR aggregator `ψ^{GC}_{2r}(y) = √(C_r(y) · C_{r + 1}(y))`. -/
noncomputable def geomCVaR (r : ℕ) (y : Fin (2 * r) → ℝ) : ℝ :=
  Real.sqrt (cvar (2 * r) r y * cvar (2 * r) (r + 1) y)

/-! ### 4. Elementary Symmetric Quotients `Q_n^*` and Balanced-Score Deviation Mean `B_n` -/

/-- `k`-th elementary symmetric polynomial `e_k(y) = ∑_{|S| = k} ∏_{i ∈ S} y_i`. -/
def elemSym {n : ℕ} (k : ℕ) (y : Fin n → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, y i

/-- Consecutive elementary symmetric quotient `f_{n, k}(y) = e_k(y) / e_{k - 1}(y)`. -/
noncomputable def elemSymQuot (n k : ℕ) (y : Fin n → ℝ) : ℝ :=
  elemSym k y / elemSym (k - 1) y

/-- Parallel sum (half harmonic mean) `a ∥ b = a b / (a + b)` (equals `(a⁻¹ + b⁻¹)⁻¹` on `ℝ_{>0}`). -/
noncomputable def parallelSum (a b : ℝ) : ℝ :=
  (a * b) / (a + b)

/-- Coordinate deletion `y_{-i} ∈ ℝ^m` obtained by omitting coordinate `i` from `y ∈ ℝ^{m + 1}`. -/
def deleteCoord {m : ℕ} (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : Fin m → ℝ :=
  y ∘ i.succAbove

/-- Central Elementary Symmetric Quotient Aggregator `Q_n^*`:
`e_{r + 1}(y) / e_r(y)` for odd `n = 2r + 1`, and `√(e_{r + 1}(y) / e_{r - 1}(y))` for even
`n = 2r`. -/
noncomputable def centralElemSymQuot (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  if n % 2 = 1 then
    elemSym (n / 2 + 1) y / elemSym (n / 2) y
  else
    Real.sqrt (elemSym (n / 2 + 1) y / elemSym (n / 2 - 1) y)

/-- Inversion-antisymmetric concave score function `h(u) = u - 1` for `u ≤ 1` and `1 - u⁻¹` for
`u > 1` (with `h(0) = -1`). -/
noncomputable def balancedScore (u : ℝ) : ℝ :=
  if u ≤ 1 then u - 1 else 1 - u⁻¹

/-- Estimating-equation sum `∑_i h(y_i / t)` defining the Balanced-Score Deviation Mean `B_n`. -/
noncomputable def balancedScoreSum {n : ℕ} (y : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, balancedScore (y i / t)

/-- Balanced-Score Deviation Mean `B_n(y)`: the unique positive root `t > 0` of
`∑_i h(y_i / t) = 0` on `ℝ_{>0}^n` (and on `balancedDomain n`). -/
noncomputable def balancedDeviationMean (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  Classical.epsilon fun t : ℝ => 0 < t ∧ balancedScoreSum y t = 0

/-- Set of strictly positive indices `I_+(y) = {i : y_i > 0}`. -/
noncomputable def posIdx {n : ℕ} (y : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => 0 < y i)

/-- Maximal nonnegative half-majority domain `{y ∈ ℝ_{≥0}^n : |{i : y_i > 0}| > n / 2}` for the
continuous strictly positive extension of `B_n`. -/
def balancedDomain (n : ℕ) : Set (Fin n → ℝ) :=
  {y | IsNonnegVec y ∧ n < 2 * (posIdx y).card}

/-! ### 5. Positive-Filtered Multiples and Analytic Domain `Ω_n` -/

/-- Positive-filtered equal-weighted harmonic mean of multiples `M_{HM}^+(y) = |I_+| / ∑_{i ∈ I_+} y_i`. -/
noncomputable def filteredHM {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ((posIdx y).card : ℝ) / ∑ i ∈ posIdx y, y i

/-- Positive-filtered aggregate multiple `M_{agg}^+(P, E) = (∑_{i ∈ I_+(E)} P_i) / (∑_{i ∈ I_+(E)} E_i)`. -/
noncomputable def filteredAgg {n : ℕ} (P E : Fin n → ℝ) : ℝ :=
  (∑ i ∈ posIdx E, P i) / (∑ i ∈ posIdx E, E i)

/-- Positive-filtered arithmetic mean of multiples `M_{AM}^+(P, E) = (1 / |I_+(E)|) ∑_{i ∈ I_+(E)} (P_i / E_i)`. -/
noncomputable def filteredAM {n : ℕ} (P E : Fin n → ℝ) : ℝ :=
  (∑ i ∈ posIdx E, P i / E i) / ((posIdx E).card : ℝ)

/-- Open positively homogeneous real-analytic domain `Ω_n` of `Q_n^*`:
`{y : e_r(y) > 0 ∧ e_{r + 1}(y) > 0}` for odd `n = 2r + 1`, and
`{y : e_{r - 1}(y) > 0 ∧ e_{r + 1}(y) > 0}` for even `n = 2r`. -/
def centralQuotientDomain (n : ℕ) : Set (Fin n → ℝ) :=
  if n % 2 = 1 then
    {y | 0 < elemSym (n / 2) y ∧ 0 < elemSym (n / 2 + 1) y}
  else
    {y | 0 < elemSym (n / 2 - 1) y ∧ 0 < elemSym (n / 2 + 1) y}

/-! ### 6. Companion Variadic Pair & Capital-Structure Definitions (Companion Propositions 16–17) -/

/-- Entrywise positive pair vector `((V_1, X_1), ..., (V_n, X_n)) ∈ (ℝ_{>0}^2)^n`. -/
def IsPosPairVec {n : ℕ} (xs : Fin n → ℝ × ℝ) : Prop :=
  ∀ i : Fin n, 0 < (xs i).1 ∧ 0 < (xs i).2

/-- Merge the last two `(V, X)` pairs of a length-`(k + 2)` peer vector into a length-`(k + 1)`
peer vector by summing their numerators and denominators. -/
def mergeLastTwoPairs {k : ℕ} (xs : Fin (k + 2) → ℝ × ℝ) : Fin (k + 1) → ℝ × ℝ :=
  fun i =>
    if h : (i : ℕ) < k then
      xs ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt h)⟩
    else
      ((xs ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩).1 +
        (xs ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).1,
       (xs ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩).2 +
        (xs ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).2)

/-- Admissible corporate-finance triple `(P, D, X) ∈ ℝ_{>0} × ℝ_{≥0} × ℝ_{>0}` of equity value,
perpetual debt, and operating earnings. -/
def IsAdmissibleTriple (t : ℝ × ℝ × ℝ) : Prop :=
  0 < t.1 ∧ 0 ≤ t.2.1 ∧ 0 < t.2.2

/-- Merge the last two `(P, D, X)` triples of a length-`(k + 2)` peer vector componentwise. -/
def mergeLastTwoTriples {k : ℕ} (xs : Fin (k + 2) → ℝ × ℝ × ℝ) : Fin (k + 1) → ℝ × ℝ × ℝ :=
  fun i =>
    if h : (i : ℕ) < k then
      xs ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt h)⟩
    else
      ((xs ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩).1 +
        (xs ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).1,
       (xs ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩).2.1 +
        (xs ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).2.1,
       (xs ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩).2.2 +
        (xs ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).2.2)

/-- Modigliani-Miller(`τ`) perpetual-debt tax-shield enterprise multiple
`Φ_τ((P_i, D_i, X_i)) = (∑_i (P_i + (1 - τ) D_i)) / (∑_i X_i)`. -/
noncomputable def mmTaxMultiple (τ : ℝ) {n : ℕ} (xs : Fin n → ℝ × ℝ × ℝ) : ℝ :=
  (∑ i : Fin n, ((xs i).1 + (1 - τ) * (xs i).2.1)) / (∑ i : Fin n, (xs i).2.2)

/-! ### Compared Declarations (11 total: 8 core theorems, 1 background lemma, 2 companion propositions) -/

/-- Theorem 7 (`lEstimator_even_duality_infinite`, L-Estimator Even-Parity Impossibility): for every
even `n = 2r ≥ 2` and every weight vector `w ∈ Δ_{n - 1}`, `Δ_dual(ψ_w) = ∞`; specifically
`D_+(ψ_w) = ∞` if `s ≥ r + 1`, and `D_-(ψ_w) = ∞` with `D_+(ψ_w) = 1` if `s ≤ r`, where
`s = maxSupportOne w`. -/
theorem lEstimator_even_duality_infinite {r : ℕ} (hr : 1 ≤ r)
    {w : Fin (2 * r) → ℝ} (hw : IsProbSimplex w) :
    dualDistortion (lEstimator w) = ⊤ ∧
    (r + 1 ≤ maxSupportOne w → dualityUpper (lEstimator w) = ⊤) ∧
    (maxSupportOne w ≤ r →
      dualityLower (lEstimator w) = ⊤ ∧ dualityUpper (lEstimator w) = 1) := by
  sorry

/-- Theorem 8 (`lEstimator_odd_support_and_median_uniqueness`, L-Estimator Odd-Parity Support
Characterization and Median Uniqueness): for every odd `n = 2r + 1 ≥ 3` and every `w ∈ Δ_{n - 1}`
with `s = maxSupportOne w`:
1. `Δ_dual(ψ_w) < ∞ ↔ s = r + 1` (equivalently `w_{r + 1} > 0` and `w_j = 0` for `j > r + 1`);
   `s ≥ r + 2 → D_+ = ∞`, and `s ≤ r → D_- = ∞`.
2. When `s = r + 1`, `D_+ = 1` and `D_- = Δ_dual = w_{r + 1}⁻²`.
3. The sample median (`w = e_{r + 1}`) is the unique L-estimator with `Δ_dual(ψ_w) = 1`, and it
   is not concave on `ℝ_{>0}^{2r + 1}`. -/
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
  sorry

/-- Theorem 9 (`coherent_owa_concavity_and_minimax_duality`, Coherent-OWA Sharp Minimax Duality):
1. For every `n ≥ 1` and `w ∈ Δ_{n - 1}`, `ψ_w` is concave on `ℝ_{>0}^n` if and only if `w` is
   nonincreasing (classical spectral-risk coherence; cf. Acerbi, 2002).
2. For every odd `n = 2r + 1 ≥ 3`, the minimum of `Δ_dual(ψ_w)` over all concave L-estimators is
   `((n + 1)/2)² = (r + 1)²`, uniquely attained by `C_{r + 1}`. -/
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
  sorry

/-- Theorem 10 (`geomCVaR_even_wall_breaker`, Even-`n` Geometric-CVaR Wall-Breaker): for every
even `n = 2r ≥ 2`, `ψ^{GC}_{2r}(y) = √(C_r(y) C_{r + 1}(y))` is a concave yield aggregator with
exact duality constants `D_+ = 1`, `D_- = Δ_dual = r(r + 1) = n(n + 2)/4`, and exact `k`-peer
survival factors `√((r - k)(r + 1 - k) / (r(r + 1))) > 0` for `1 ≤ k ≤ r - 1` and `0` for
`r ≤ k ≤ 2r`. -/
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
  sorry

/-- Theorem 11 (`concave_duality_breakdown_tradeoff_and_balanced_mean`, Universal Concave
Duality-Breakdown Trade-Off and Simultaneous Sharpness across All Dimensions):
1. For every `n ≥ 3`, every positive map `ψ` satisfying (S), (H), (C) (without assuming (M) or
   (N)), and every `1 ≤ k < n / 2`:
   `D_+(ψ) · D_-(ψ)^{1/2} ≥ ((n - k)/(n - 2k)) · c_k(ψ)`, hence
   `Δ_dual(ψ)^{3/2} ≥ ((n - k)/(n - 2k)) · c_k(ψ)`, and if `Δ_dual(ψ) = 1` then
   `c_k(ψ) ≤ (n - 2k)/(n - k)`.
2. For every `n ≥ 2`, the Balanced-Score Deviation Mean `B_n` is well-defined as the unique
   positive root of `∑ h(y_i / t) = 0`, is a strictly coordinatewise increasing concave yield
   aggregator with `Δ_dual(B_n) = 1`, achieves `c_k(B_n) = (n - 2k)_+ / (n - k)` for `1 ≤ k < n`
   and `c_n(B_n) = 0` (simultaneously attaining Part 1 equality at every admissible `(n, k)`),
   and extends continuously and uniquely as a strictly positive function to `balancedDomain n`. -/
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
  sorry

/-- Theorem 12 (`half_sample_breakdown_impossibility`, Half-Sample Breakdown Impossibility for
Finite-Duality Aggregators): for every `n ≥ 2`, `n / 2 ≤ k ≤ n`, and every positive map `ψ`
satisfying (S), (H), (M) (without assuming (C) or (N)):
1. If `k ≤ n - 1` and `D_+(ψ) < ∞`, then `ψ(1_{n - k}, u · 1_k) ≤ √(u · D_+(ψ))` for all
   `u ∈ (0, 1)`.
2. For all `n / 2 ≤ k ≤ n`, `c_k(ψ) > 0 → D_+(ψ) = Δ_dual(ψ) = ∞`.
3. Sharpness at even `n = 2r`: both `B_{2r}` and `Q_{2r}^*` satisfy `ψ(1_r, u · 1_r) = √u` for
   all `u ∈ (0, 1)`. -/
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
  sorry

/-- Classical Background Lemma 13 (`parallelSum_recurrence_and_marcusLopes_superadditivity`;
credited to Marcus & Lopes 1957, McLeod 1959, Bullen & Marcus 1961, Ando 1983, Anderson-Morley-
Trapp 1984, and Sra 2018/2020):
1. For all `m ≥ 1` (`n = m + 1 ≥ 2`), `2 ≤ k ≤ m + 1`, and `y ∈ ℝ_{>0}^{m + 1}`,
   `f_{n, k}(y) = (1/k) ∑_i (y_i ∥ f_{n - 1, k - 1}(y_{-i}))`.
2. For `a, b, c, d > 0`, `(a + c) ∥ (b + d) - (a ∥ b + c ∥ d) = (ad - bc)² / ((a+b)(c+d)(a+b+c+d)) ≥ 0`
   and `parallelSum` is strictly increasing in both arguments; consequently every `f_{n, k}`
   (`n ≥ 1`, `1 ≤ k ≤ n`) is superadditive, concave, and strictly coordinatewise increasing on
   `ℝ_{>0}^n`. -/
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
  sorry

/-- Theorem 14 (`centralElemSymQuotient_properties_and_gap`, Central Elementary Symmetric Quotient
Aggregator `Q_n^*`: Closed-Form Concave Self-Duality, Maximal Breakdown Count, and Exact Gap to
`B_n`):
1-2. For every `n ≥ 2`, `Q_n^*` is a strictly coordinatewise increasing concave yield aggregator
     with exact Yield-Multiple Self-Duality `Q_n^*(y) Q_n^*(y⁻¹) = 1` (`Δ_dual(Q_n^*) = 1`).
3. Exact survival curves for odd `n = 2r + 1` and even `n = 2r`.
4. Exact comparison with `B_n`: equality `c_r(Q_{2r + 1}^*) = 1/(r + 1) = c_r(B_{2r + 1})` at
   the odd maximal survival index, and exact strictly positive algebraic gap formulas at every
   other admissible `(n, k)` (`1 ≤ k < n / 2`). -/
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
  sorry

/-- Theorem 15 (`zeroEarnings_cliffs_and_centralQuotient_smooth_extension`, Zero-Earnings Analytic
Continuity and Simultaneous-Zero Positive Slope of `Q_n^*` vs. Positive-Filtered Valuation Cliffs):
1. Positive-filtered valuation cliffs as peer `i₀`'s earnings `ε` cross zero from `0⁺` to `0⁻`:
   `M_{HM}^+` drops by the exact factor `(n - 1)/n`, `M_{agg}^+` drops by `1 - P_{i₀} / ∑ P_i`
   (equaling `(n - 1)/n` if and only if `P_{i₀} = (1/(n - 1)) ∑_{i ≠ i₀} P_i`), and `M_{AM}^+`
   diverges as `P_{i₀}/(n ε) → +∞` from `0⁺` while approaching a finite value from `0⁻`.
2. For every `n ≥ 3`, `Ω_n` is open and positively homogeneous, `ℝ_{≥0}^n ∩ Ω_n` consists of
   nonnegative vectors with at least `⌊n/2⌋ + 1` positive entries, both `Q_n^*` and
   `M_n^* = 1 / Q_n^*` are strictly positive and real-analytic (`C^ω`, hence `C^∞`) on `Ω_n`, and
   at every `y ∈ ℝ_{≥0}^n ∩ Ω_n` and every zero coordinate `y_i = 0`, `∂Q_n^*/∂y_i > 0` and
   `∂M_n^*/∂y_i < 0` (even under simultaneous zeros).
3. Domain caveats: at `n = 2`, `Q_2^*(y_1, 0) = 0`; at `n = 4`, `(4, -1, -1, 0) ∈ Ω_4` has
   `∂(e_3 / e_1)/∂y_4 = -9/2 < 0`; at `n = 3` with `y_1, y_2 > 0`,
   `(y_1, y_2, y_3) ∈ Ω_3 ↔ y_3 > -(y_1 ∥ y_2)`. -/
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
  sorry

/-- Companion Proposition 16 (`variadic_pair_merge_envelope_and_breakdown`, Merge-Invariance vs.
1-Peer Breakdown for Variadic Pair Aggregators): for any `ρ ≥ 1` and any variadic family
`F_n : (ℝ_{>0}^2)^n → ℝ_{>0}` calibrated at `n = 1` with bounded single-merge distortion `ρ`,
`F_n` lies in the sharp multiplicative envelope `ρ^{±(n - 1)} (∑ V_i / ∑ X_i)` (unique at
`ρ = 1`, sharp via `F_n^±` for every `ρ ≥ 1`), and for every `n ≥ 1` and every coordinate `i`,
replacing a single peer suffices to drive `F_n → +∞` as `V_i → +∞` (holding other inputs fixed)
or `F_n → 0` as `X_i → +∞` (holding other inputs fixed). -/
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
  sorry

/-- Companion Proposition 17 (`mm_tau_enterprise_multiple_uniqueness_and_gap`, Axiomatic
Modigliani-Miller(`τ`) Perpetual-Debt Tax-Shield Enterprise Multiple): for every tax rate
`τ ∈ [0, 1)`, a variadic family `G_n` on admissible triples `(P, D, X)` satisfies unlevered
single-firm calibration, exact last-two-triple merge invariance, and unary MM(`τ`) perpetual-debt
recapitalization invariance (under the common-rate perpetual-debt conservation law
`P' + (1 - τ) D' = P + (1 - τ) D`) if and only if `G_n = Φ_τ` on all nonempty admissible inputs
(`n ≥ 1`); `Φ_τ` moreover obeys full `n`-ary recapitalization invariance, and the gross
equity-plus-debt multiple `Φ_0 = (∑ (P_i + D_i)) / (∑ X_i)` (matching aggregate EV/EBIT when
`X_i = EBIT_i` and net enterprise-value adjustments vanish) carries the exact deterministic gap
`Φ_0 - Φ_τ = τ (∑ D_i) / (∑ X_i) ≥ 0` (strictly positive whenever `τ > 0` and `∑ D_i > 0`). -/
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
  sorry

end DualityConcavityMultipleAggregators
