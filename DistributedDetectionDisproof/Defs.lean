/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENNReal.Real
public import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

/-!
# Core Definitions for `DistributedDetectionDisproof`

Pure term-mode specification definitions matching `Challenge.lean` verbatim:
`probSimplex`, `IsDeterministic`, `IsChannel`, `InVI`, `outDist`, `kl`, `weightedDiv`,
`constraintVal`, `fVI`, `compressors`, `trainLaw`, `testLaw`, `halves`, and `splitExponent`.
-/

@[expose] public section

namespace Arxiv1903_05819

open scoped BigOperators

/-- The probability simplex `𝒫([n])` as real vectors. -/
def probSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- `a ∈ 𝒫([K])` is deterministic if `a_j = 1` for some `j`. -/
def IsDeterministic {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∃ j, v j = 1

/-- A channel `W ∈ 𝒫(𝒵|𝒳)`: every row `W x` is a distribution on `𝒵`. -/
def IsChannel {M L : ℕ} (W : Fin M → Fin L → ℝ) : Prop :=
  ∀ x, W x ∈ probSimplex L

/-- The class `𝒱_I`: channels such that every output `z` has an input `x_z`
with `V(z|x_z) = 1` (rows contain a permutation of the rows of `I_L`). -/
def InVI {M L : ℕ} (V : Fin M → Fin L → ℝ) : Prop :=
  IsChannel V ∧ ∀ z, ∃ x, V x z = 1

/-- The output marginal `PW` induced by `P` and the channel `W`. -/
def outDist {M L : ℕ} (P : Fin M → ℝ) (W : Fin M → Fin L → ℝ) :
    Fin L → ℝ :=
  fun z => ∑ x, P x * W x z

open Classical in
/-- KL divergence `D(Q‖R) = ∑ Q(z) log (Q(z)/R(z))` (natural log), equal to
`∞` unless `Q ≪ R`. -/
noncomputable def kl {L : ℕ} (Q R : Fin L → ℝ) : ENNReal :=
  if ∀ z, R z = 0 → Q z = 0 then
    ENNReal.ofReal (∑ z, Q z * Real.log (Q z / R z))
  else ⊤

/-- The weighted sum `∑_k (a_k D(Q_k‖P W_k) + α b_k D(Q̃_k‖P' W_k))`. -/
noncomputable def weightedDiv {K M L : ℕ} (α : ℝ) (a b : Fin K → ℝ)
    (W : Fin K → Fin M → Fin L → ℝ) (Q Qt : Fin K → Fin L → ℝ)
    (P P' : Fin M → ℝ) : ENNReal :=
  ∑ k, (ENNReal.ofReal (a k) * kl (Q k) (outDist P (W k)) +
    ENNReal.ofReal (α * b k) * kl (Qt k) (outDist P' (W k)))

/-- Feasibility functional of `𝒬_{λ,𝒱_I}(α, a, b, 𝒲)`:
`min_{P̃ ∈ 𝒫(𝒳)} ∑_k (a_k D(Q_k‖P̃W_k) + α b_k D(Q̃_k‖P̃W_k))`. -/
noncomputable def constraintVal {K M L : ℕ} (α : ℝ) (a b : Fin K → ℝ)
    (W : Fin K → Fin M → Fin L → ℝ) (Q Qt : Fin K → Fin L → ℝ) : ENNReal :=
  ⨅ (Pt : Fin M → ℝ) (_ : Pt ∈ probSimplex M), weightedDiv α a b W Q Qt Pt Pt

/-- Optimal type-II exponent `f_α(a, b, λ)` when the second training sequence is
pre-processed by a channel in `𝒱_I` (Eqn. (25) of arXiv:1903.05819v3):
`min_{(Q,Q̃) ∈ 𝒬_{λ,𝒱_I}} ∑_k (a_k D(Q_k‖P₂W_k) + α b_k D(Q̃_k‖P₁W_k))`. -/
noncomputable def fVI {K M L : ℕ} (α lam : ℝ) (P1 P2 : Fin M → ℝ)
    (W : Fin K → Fin M → Fin L → ℝ) (a b : Fin K → ℝ) : ENNReal :=
  ⨅ (Q : Fin K → Fin L → ℝ) (Qt : Fin K → Fin L → ℝ)
    (_ : ∀ k, Q k ∈ probSimplex L) (_ : ∀ k, Qt k ∈ probSimplex L)
    (_ : constraintVal α a b W Q Qt ≤ ENNReal.ofReal lam),
    weightedDiv α a b W Q Qt P2 P1


/-- Two onto compressors on four input letters, represented as channels. -/
def compressors (k : Fin 2) (x : Fin 4) (z : Fin 3) : ℝ :=
  if (![![0,0,1,2], ![0,1,2,2]] : Fin 2 → Fin 4 → Fin 3) k x = z then 1 else 0

/-- First training source. -/
noncomputable def trainLaw (e : ℝ) : Fin 4 → ℝ := ![e, 1/2-e, e, 1/2-e]

/-- Test source under the alternative. -/
noncomputable def testLaw (e : ℝ) : Fin 4 → ℝ := ![1/2-e, e, 1/2-e, e]

/-- Equal allocation to the two compressors. -/
noncomputable def halves : Fin 2 → ℝ := fun _ => 1/2

/-- Equation (25) for the four-letter family, with V the first compressor. -/
noncomputable def splitExponent (e : ℝ) (a b : Fin 2 → ℝ) : ENNReal :=
  fVI 1 (1/100) (trainLaw e) (testLaw e) compressors a b

end Arxiv1903_05819
