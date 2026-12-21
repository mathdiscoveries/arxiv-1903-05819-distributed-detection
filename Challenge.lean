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

/-! # Allocation in distributed detection under equation (25)
The definitions fix the full optimization problem and the four-letter family.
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

theorem compressor_data (e : ℝ) (he : 0 < e) (hle : e ≤ 1/1000) :
    trainLaw e ∈ probSimplex 4 ∧ testLaw e ∈ probSimplex 4 ∧
    (∀ x, 0 < trainLaw e x) ∧ (∀ x, 0 < testLaw e x) ∧
    halves ∈ probSimplex 2 ∧
    ∀ k, InVI (compressors k) ∧ ∀ x, IsDeterministic (compressors k x) := by
  sorry

theorem kl_event_tilt {L : ℕ} {Q R : Fin L → ℝ} (hQ : Q ∈ probSimplex L)
    (hR : R ∈ probSimplex L) (E : Finset (Fin L)) (t : ℝ) :
    ENNReal.ofReal (t * (∑ z ∈ E, Q z) - (Real.exp t - 1) * (∑ z ∈ E, R z)) ≤ kl Q R := by
  sorry

theorem feasible_event_mass (Q Qt : Fin 2 → Fin 3 → ℝ) (hQ : ∀ k, Q k ∈ probSimplex 3)
    (hQt : ∀ k, Qt k ∈ probSimplex 3)
    (hf : constraintVal 1 halves halves compressors Q Qt ≤ ENNReal.ofReal (1/100)) :
    159/400 ≤ (Q 0 2 + Q 1 1 + Qt 0 1 + Qt 1 0) / 2 := by
  sorry

theorem center_bounds (e : ℝ) (he : 0 < e) (hle : e ≤ 1/1000) :
    ENNReal.ofReal (3379/2000) < splitExponent e halves halves ∧
    ENNReal.ofReal (159/400 * Real.log (1/e) - 2*(1-e)) ≤ splitExponent e halves halves := by
  sorry

theorem boundary_bound (e : ℝ) (he : 0 < e) (hle : e ≤ 1/1000)
    (a b : Fin 2 → ℝ) (ha : a ∈ probSimplex 2) (hb : b ∈ probSimplex 2)
    (edge : (∃ i, a i = 0) ∨ (∃ i, b i = 0)) :
    splitExponent e a b ≤ ENNReal.ofReal (2 * Real.log (1000/499)) ∧
      2 * Real.log (1000/499) < 7/5 := by
  sorry

theorem split_finite (e : ℝ) (he : 0 < e) (hle : e ≤ 1/1000) (a b : Fin 2 → ℝ) :
    splitExponent e a b < ⊤ := by
  sorry

theorem fVI_attains {P1 P2 : Fin 4 → ℝ} {W : Fin 2 → Fin 4 → Fin 3 → ℝ}
    (hW : ∀ k, IsChannel (W k))
    (h1 : ∀ k z, 0 < outDist P1 (W k) z) (h2 : ∀ k z, 0 < outDist P2 (W k) z) :
    ∃ a b : Fin 2 → ℝ, a ∈ probSimplex 2 ∧ b ∈ probSimplex 2 ∧
      ∀ c d, c ∈ probSimplex 2 → d ∈ probSimplex 2 →
        fVI 1 (1/100) P1 P2 W c d ≤ fVI 1 (1/100) P1 P2 W a b := by
  sorry

theorem both_split (e : ℝ) (he : 0 < e) (hle : e ≤ 1/1000) :
    (∃ a b, a ∈ probSimplex 2 ∧ b ∈ probSimplex 2 ∧
      ∀ c d, c ∈ probSimplex 2 → d ∈ probSimplex 2 →
        splitExponent e c d ≤ splitExponent e a b) ∧
    ∀ a b, a ∈ probSimplex 2 → b ∈ probSimplex 2 →
      (∀ c d, c ∈ probSimplex 2 → d ∈ probSimplex 2 →
        splitExponent e c d ≤ splitExponent e a b) →
      (∀ k, 0 < a k) ∧ (∀ k, 0 < b k) := by
  sorry

theorem growing_gap (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
      ∀ a b, a ∈ probSimplex 2 → b ∈ probSimplex 2 →
        ((∃ i, a i = 0) ∨ (∃ i, b i = 0)) →
        B < (splitExponent e halves halves).toReal - (splitExponent e a b).toReal := by
  sorry

end Arxiv1903_05819
