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
# Core Definitions (`DualityConcavityMultipleAggregators.Defs`)

Core definitions for yield aggregators, reciprocal multiple aggregators, Yield-Multiple Duality
Distortion, `k`-peer zero-earnings survival factors, L-estimators (OWA aggregators), lower-tail
CVaR and Geometric-CVaR, elementary symmetric quotients `Q_n^*`, the Balanced-Score Deviation
Mean `B_n`, positive-filtered multiples, and companion variadic pair / capital-structure
aggregators.

Definitions in this file match `Challenge.lean` verbatim.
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

end DualityConcavityMultipleAggregators
