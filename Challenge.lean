/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENNReal.Real

set_option autoImplicit false

/-!
# Palomar Challenge: Disproof of Conjecture 5 of He, Zhou, and Tan (arXiv:1903.05819v3)

Standalone statement-first specification for Conjecture 5 of He, Zhou, and Tan,
*Distributed Detection with Empirically Observed Statistics* (`arXiv:1903.05819v3`, Sec. II-E1;
optimal type-II exponent `f_α(a, b, λ)` given by Eqn. (25)).

All 9 specification definitions (`probSimplex`, `IsDeterministic`, `IsChannel`, `InVI`, `outDist`,
`kl`, `weightedDiv`, `constraintVal`, `fVI`) are pure term-mode (zero tactic blocks; `sorry`
appears only as theorem proof placeholders). Exposes both compared refutation theorems:
1. `Arxiv1903_05819.not_conjecture_5_strictly_positive`
2. `Arxiv1903_05819.not_conjecture_5`

Generated and checked by AI systems.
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

/-- **Strictly positive interior refutation of Conjecture 5 (arXiv 1903.05819v3).**
All entries of `P1, P2, W_0, W_1` are strictly positive and `α, lam > 0`. -/
theorem not_conjecture_5_strictly_positive :
    ¬ (∀ (K M L : ℕ) (_hK : 0 < K)
      (W : Fin K → Fin M → Fin L → ℝ) (_hW : ∀ k, IsChannel (W k))
      (_hWpos : ∀ k x z, 0 < W k x z)
      (V : Fin M → Fin L → ℝ) (_hV : InVI V)
      (P1 P2 : Fin M → ℝ) (_hP1 : P1 ∈ probSimplex M) (_hP2 : P2 ∈ probSimplex M)
      (_hP1pos : ∀ x, 0 < P1 x) (_hP2pos : ∀ x, 0 < P2 x)
      (α lam : ℝ) (_hα : 0 < α) (_hlam : 0 < lam),
      ∃ a b : Fin K → ℝ, a ∈ probSimplex K ∧ b ∈ probSimplex K ∧
        IsDeterministic a ∧ IsDeterministic b ∧
        ∀ a' b' : Fin K → ℝ, a' ∈ probSimplex K → b' ∈ probSimplex K →
          fVI α lam P1 P2 W a' b' ≤ fVI α lam P1 P2 W a b) := by
  sorry

/-- **Exact negation of `Arxiv1903_05819.conjecture_5` (derived from the strictly
positive interior counterexample).** -/
theorem not_conjecture_5 :
    ¬ (∀ (K M L : ℕ) (_hK : 0 < K)
      (W : Fin K → Fin M → Fin L → ℝ) (_hW : ∀ k, IsChannel (W k))
      (V : Fin M → Fin L → ℝ) (_hV : InVI V)
      (P1 P2 : Fin M → ℝ) (_hP1 : P1 ∈ probSimplex M) (_hP2 : P2 ∈ probSimplex M)
      (α lam : ℝ) (_hα : 0 ≤ α) (_hlam : 0 ≤ lam),
      ∃ a b : Fin K → ℝ, a ∈ probSimplex K ∧ b ∈ probSimplex K ∧
        IsDeterministic a ∧ IsDeterministic b ∧
        ∀ a' b' : Fin K → ℝ, a' ∈ probSimplex K → b' ∈ probSimplex K →
          fVI α lam P1 P2 W a' b' ≤ fVI α lam P1 P2 W a b) := by
  sorry

end Arxiv1903_05819
