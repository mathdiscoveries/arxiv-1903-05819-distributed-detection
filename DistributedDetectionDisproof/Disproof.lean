/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DistributedDetectionDisproof.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

/-!
# Pure-Kernel Strictly-Positive Disproof of Conjecture 5 (arXiv 1903.05819v3)

Pure-kernel strictly positive disproof of Conjecture 5 of He, Zhou, and Tan
(`arXiv:1903.05819v3`, Sec. II-E1) with explicit minimal Mathlib tactic imports (zero umbrella
imports).

Refutes `Arxiv1903_05819.conjecture_5` with a strictly positive finite-valued counterexample
(`K = 2`, `M = 3`, `L = 3`, `α = 1 > 0`, `lam = 1/64 > 0`, `V = I_3 ∈ 𝒱_I`, `ε = Real.exp (-260)`):
1. For all four deterministic pairs `(a, b) ∈ {e_0, e_1}²`,
   `fVI 1 (1/64) P1 P2 W a b ≤ ENNReal.ofReal 2`.
2. For the mixed pair `a' = (1, 0)`, `b' = (1/2, 1/2)`,
   `ENNReal.ofReal 8 ≤ fVI 1 (1/64) P1 P2 W a' b'`.
-/

@[expose] public section

namespace Arxiv1903_05819

open scoped BigOperators

private lemma identity_in_VI (L : ℕ) :
    InVI (fun x z : Fin L => if x = z then (1 : ℝ) else 0) := by
  unfold InVI IsChannel
  refine ⟨fun x => ?_, fun z => ⟨z, by simp⟩⟩
  simp only [probSimplex, Set.mem_setOf_eq]
  refine ⟨fun z => ?_, ?_⟩
  · split_ifs <;> norm_num
  · simp

private lemma kl_self {L : ℕ} (Q : Fin L → ℝ) : kl Q Q = 0 := by
  unfold kl
  rw [if_pos (fun _ h => h)]
  have hsum : ∑ z, Q z * Real.log (Q z / Q z) = 0 := by
    refine Finset.sum_eq_zero (fun z _ => ?_)
    by_cases hz : Q z = 0
    · simp [hz]
    · rw [div_self hz, Real.log_one, mul_zero]
  rw [hsum, ENNReal.ofReal_zero]

private noncomputable def eps : ℝ := Real.exp (-260)

private lemma eps_pos : 0 < eps := Real.exp_pos (-260)

private lemma eps_le_one_eighth : eps ≤ 1 / 8 := by
  unfold eps
  rw [Real.exp_neg]
  have h : (8 : ℝ) ≤ Real.exp 260 := by
    have := Real.add_one_le_exp (260 : ℝ)
    linarith
  have hpos : (0 : ℝ) < 8 := by norm_num
  simpa [one_div] using inv_anti₀ hpos h

private lemma exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg]
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) h

private lemma exp_255_mul_three_eps_le_one : Real.exp 255 * (3 * eps) ≤ 1 := by
  unfold eps
  have hmul : Real.exp 255 * (3 * Real.exp (-260)) = 3 * (Real.exp 5)⁻¹ := by
    calc Real.exp 255 * (3 * Real.exp (-260))
        = 3 * (Real.exp 255 * Real.exp (-260)) := by ring
      _ = 3 * Real.exp (255 + (-260)) := by rw [← Real.exp_add]
      _ = 3 * Real.exp (-5) := by norm_num
      _ = 3 * (Real.exp 5)⁻¹ := by rw [Real.exp_neg]
  rw [hmul]
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by
    have := Real.add_one_le_exp (5 : ℝ)
    linarith
  have hinv : (Real.exp 5)⁻¹ ≤ 1 / 6 := by
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 6) h5
  linarith

private noncomputable def P1_p : Fin 3 → ℝ := ![1 - 2 * eps, eps, eps]
private noncomputable def P2_p : Fin 3 → ℝ := ![eps, 1 - 2 * eps, eps]
private def e2_p : Fin 3 → ℝ := ![0, 0, 1]

private noncomputable def W0_p : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2 - eps, eps, 1 / 2], ![eps, 1 / 2 - eps, 1 / 2], ![eps, eps, 1 - 2 * eps]]

private noncomputable def W1_p : Fin 3 → Fin 3 → ℝ :=
  ![![1 - 2 * eps, eps, eps], ![1 - 2 * eps, eps, eps], ![eps, 1 - 2 * eps, eps]]

private noncomputable def W_p : Fin 2 → Fin 3 → Fin 3 → ℝ := ![W0_p, W1_p]
private def V_p : Fin 3 → Fin 3 → ℝ := fun x z => if x = z then (1 : ℝ) else 0

private def e0_2p : Fin 2 → ℝ := ![1, 0]
private def e1_2p : Fin 2 → ℝ := ![0, 1]
private noncomputable def b_mix_p : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private lemma P1_p_pos : ∀ x : Fin 3, 0 < P1_p x := by
  intro x
  have h1 := eps_pos
  have h2 := eps_le_one_eighth
  fin_cases x <;> simp [P1_p] <;> linarith

private lemma P2_p_pos : ∀ x : Fin 3, 0 < P2_p x := by
  intro x
  have h1 := eps_pos
  have h2 := eps_le_one_eighth
  fin_cases x <;> simp [P2_p] <;> linarith

private lemma W_p_pos : ∀ k : Fin 2, ∀ x z : Fin 3, 0 < W_p k x z := by
  intro k x z
  have h1 := eps_pos
  have h2 := eps_le_one_eighth
  fin_cases k <;> fin_cases x <;> fin_cases z <;> simp [W_p, W0_p, W1_p] <;> linarith

private lemma P1_p_mem : P1_p ∈ probSimplex 3 := by
  refine ⟨fun x => (P1_p_pos x).le, ?_⟩
  simp [P1_p, Fin.sum_univ_three]; ring

private lemma P2_p_mem : P2_p ∈ probSimplex 3 := by
  refine ⟨fun x => (P2_p_pos x).le, ?_⟩
  simp [P2_p, Fin.sum_univ_three]; ring

private lemma e2_p_mem : e2_p ∈ probSimplex 3 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [e2_p]
  · simp [e2_p, Fin.sum_univ_three]

private lemma e0_2p_mem : e0_2p ∈ probSimplex 2 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [e0_2p]
  · simp [e0_2p, Fin.sum_univ_two]

private lemma b_mix_p_mem : b_mix_p ∈ probSimplex 2 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [b_mix_p]
  · simp [b_mix_p, Fin.sum_univ_two]; norm_num

private lemma W_p_isChannel : ∀ k : Fin 2, IsChannel (W_p k) := by
  intro k x
  refine ⟨fun z => (W_p_pos k x z).le, ?_⟩
  fin_cases k <;> fin_cases x <;> simp [W_p, W0_p, W1_p, Fin.sum_univ_three] <;> ring

private lemma outDist_mem_probSimplex_p {M L : ℕ} {P : Fin M → ℝ} {W : Fin M → Fin L → ℝ}
    (hP : P ∈ probSimplex M) (hW : IsChannel W) :
    outDist P W ∈ probSimplex L := by
  refine ⟨fun z => Finset.sum_nonneg (fun x _ => mul_nonneg (hP.1 x) ((hW x).1 z)), ?_⟩
  simp only [outDist]
  rw [Finset.sum_comm]
  have h1 : ∀ x : Fin M, ∑ z : Fin L, P x * W x z = P x := fun x => by
    rw [← Finset.mul_sum, (hW x).2, mul_one]
  simp_rw [h1]
  exact hP.2

private lemma outDist_pos_of_channel_pos {M L : ℕ} {P : Fin M → ℝ} {W : Fin M → Fin L → ℝ}
    (hP : P ∈ probSimplex M) (hWpos : ∀ x z, 0 < W x z) :
    ∀ z, 0 < outDist P W z := by
  intro z
  have hex : ∃ x : Fin M, 0 < P x := by
    by_contra hall
    push Not at hall
    have hzero : ∑ x : Fin M, P x = 0 :=
      Finset.sum_eq_zero (fun x _ => le_antisymm (hall x) (hP.1 x))
    linarith [hP.2]
  obtain ⟨x0, hx0⟩ := hex
  unfold outDist
  have hle : P x0 * W x0 z ≤ ∑ x : Fin M, P x * W x z :=
    Finset.single_le_sum (fun x _ => mul_nonneg (hP.1 x) (hWpos x z).le) (Finset.mem_univ x0)
  exact lt_of_lt_of_le (mul_pos hx0 (hWpos x0 z)) hle

private lemma outDist_P1_W1_eq_P2_W1 : outDist P1_p W1_p = outDist P2_p W1_p := by
  funext z
  fin_cases z <;> simp [outDist, P1_p, P2_p, W1_p, Fin.sum_univ_three] <;> ring

private lemma term_kl_ge (K q r : ℝ) (hq : 0 ≤ q) (hr : 0 < r) :
    q * (1 + K) - Real.exp K * r ≤ q * Real.log (q / r) := by
  rcases hq.eq_or_lt with rfl | hqpos
  · simp; positivity
  · have hpos : 0 < Real.exp K * r / q := by positivity
    have hexp := Real.add_one_le_exp (Real.log (Real.exp K * r / q))
    rw [Real.exp_log hpos] at hexp
    have hlog : Real.log (Real.exp K * r / q) = K - Real.log (q / r) := by
      rw [Real.log_div (by positivity) hqpos.ne', Real.log_mul (Real.exp_pos K).ne' hr.ne',
          Real.log_exp, Real.log_div hqpos.ne' hr.ne']
      ring
    have h1 : 1 + K - Real.exp K * r / q ≤ Real.log (q / r) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hqpos.le
    have hmul : q * (1 + K - Real.exp K * r / q) = q * (1 + K) - Real.exp K * r := by
      field_simp [hqpos.ne']
    linarith

private lemma kl_sum_nonneg {L : ℕ} {Q R : Fin L → ℝ}
    (hQ : Q ∈ probSimplex L) (hR : R ∈ probSimplex L) (hRpos : ∀ z, 0 < R z) :
    0 ≤ ∑ z : Fin L, Q z * Real.log (Q z / R z) := by
  have hterm : ∀ z : Fin L, Q z - R z ≤ Q z * Real.log (Q z / R z) := fun z => by
    have h := term_kl_ge 0 (Q z) (R z) (hQ.1 z) (hRpos z)
    simpa [Real.exp_zero] using h
  have hsum := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hterm z)
  rw [Finset.sum_sub_distrib, hQ.2, hR.2, sub_self] at hsum
  exact hsum

private lemma kl_eq_ofReal_of_pos {L : ℕ} {Q R : Fin L → ℝ} (hRpos : ∀ z, 0 < R z) :
    kl Q R = ENNReal.ofReal (∑ z : Fin L, Q z * Real.log (Q z / R z)) := by
  unfold kl
  rw [if_pos (fun z hz => absurd hz (hRpos z).ne')]

private lemma kl_sum_ge_constraint {L : ℕ} {Q R : Fin L → ℝ}
    (hQ : Q ∈ probSimplex L) (hR : R ∈ probSimplex L) (hRpos : ∀ z, 0 < R z)
    (S : Finset (Fin L)) :
    (1 / 2) * (∑ z ∈ S, R z) - ∑ z ∈ S, Q z ≤ ∑ z : Fin L, Q z * Real.log (Q z / R z) := by
  rw [← Finset.sum_add_sum_compl S]
  have hS : ∀ z ∈ S, -(1 / 2) * R z ≤ Q z * Real.log (Q z / R z) := fun z _ => by
    have h := term_kl_ge (-1) (Q z) (R z) (hQ.1 z) (hRpos z)
    have h2 : Real.exp (-1) * R z ≤ (1 / 2) * R z :=
      mul_le_mul_of_nonneg_right exp_neg_one_le_half (hRpos z).le
    linarith
  have hSc : ∀ z ∈ Sᶜ, Q z - R z ≤ Q z * Real.log (Q z / R z) := fun z _ => by
    have h := term_kl_ge 0 (Q z) (R z) (hQ.1 z) (hRpos z)
    simpa [Real.exp_zero] using h
  have hs1 := Finset.sum_le_sum hS
  have hs2 := Finset.sum_le_sum hSc
  rw [← Finset.mul_sum] at hs1
  rw [Finset.sum_sub_distrib] at hs2
  have hQsum : ∑ z ∈ S, Q z + ∑ z ∈ Sᶜ, Q z = 1 := by
    rw [Finset.sum_add_sum_compl, hQ.2]
  have hRsum : ∑ z ∈ S, R z + ∑ z ∈ Sᶜ, R z = 1 := by
    rw [Finset.sum_add_sum_compl, hR.2]
  linarith

private lemma kl_sum_ge_objective {L : ℕ} {Q R : Fin L → ℝ}
    (hQ : Q ∈ probSimplex L) (hR : R ∈ probSimplex L) (hRpos : ∀ z, 0 < R z)
    (S : Finset (Fin L)) :
    256 * (∑ z ∈ S, Q z) - Real.exp 255 * (∑ z ∈ S, R z) - 1 ≤
      ∑ z : Fin L, Q z * Real.log (Q z / R z) := by
  rw [← Finset.sum_add_sum_compl S]
  have hS : ∀ z ∈ S, 256 * Q z - Real.exp 255 * R z ≤ Q z * Real.log (Q z / R z) := fun z _ => by
    have h := term_kl_ge 255 (Q z) (R z) (hQ.1 z) (hRpos z)
    linarith
  have hSc : ∀ z ∈ Sᶜ, -R z ≤ Q z * Real.log (Q z / R z) := fun z _ => by
    have h := term_kl_ge (-1) (Q z) (R z) (hQ.1 z) (hRpos z)
    have h2 : Real.exp (-1) * R z ≤ R z := by
      have := exp_neg_one_le_half
      nlinarith [hRpos z]
    linarith
  have hs1 := Finset.sum_le_sum hS
  have hs2 := Finset.sum_le_sum hSc
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs1
  rw [Finset.sum_neg_distrib] at hs2
  have hRc_le : ∑ z ∈ Sᶜ, R z ≤ 1 := by
    have htot : ∑ z ∈ S, R z + ∑ z ∈ Sᶜ, R z = 1 := by
      rw [Finset.sum_add_sum_compl, hR.2]
    have hnn : 0 ≤ ∑ z ∈ S, R z := Finset.sum_nonneg (fun z _ => (hRpos z).le)
    linarith
  linarith

private lemma W0_p_pos : ∀ x z : Fin 3, 0 < W0_p x z := W_p_pos 0
private lemma W1_p_pos : ∀ x z : Fin 3, 0 < W1_p x z := W_p_pos 1
private lemma W0_p_isChannel : IsChannel W0_p := W_p_isChannel 0
private lemma W1_p_isChannel : IsChannel W1_p := W_p_isChannel 1

private lemma weightedDiv_mix_eq_ofReal (Q Qt : Fin 2 → Fin 3 → ℝ)
    (hQ : ∀ k, Q k ∈ probSimplex 3) (hQt : ∀ k, Qt k ∈ probSimplex 3)
    (P P' : Fin 3 → ℝ) (hP : P ∈ probSimplex 3) (hP' : P' ∈ probSimplex 3) :
    weightedDiv 1 e0_2p b_mix_p W_p Q Qt P P' =
      ENNReal.ofReal
        ((∑ z : Fin 3, Q 0 z * Real.log (Q 0 z / outDist P W0_p z)) +
         (1 / 2) * (∑ z : Fin 3, Qt 0 z * Real.log (Qt 0 z / outDist P' W0_p z)) +
         (1 / 2) * (∑ z : Fin 3, Qt 1 z * Real.log (Qt 1 z / outDist P' W1_p z))) := by
  have hPW0_pos := outDist_pos_of_channel_pos hP W0_p_pos
  have hP'W0_pos := outDist_pos_of_channel_pos hP' W0_p_pos
  have hP'W1_pos := outDist_pos_of_channel_pos hP' W1_p_pos
  have hPW0_mem := outDist_mem_probSimplex_p hP W0_p_isChannel
  have hP'W0_mem := outDist_mem_probSimplex_p hP' W0_p_isChannel
  have hP'W1_mem := outDist_mem_probSimplex_p hP' W1_p_isChannel
  have hnn0 := kl_sum_nonneg (hQ 0) hPW0_mem hPW0_pos
  have hnn1 := kl_sum_nonneg (hQt 0) hP'W0_mem hP'W0_pos
  have hnn2 := kl_sum_nonneg (hQt 1) hP'W1_mem hP'W1_pos
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  simp only [weightedDiv, Fin.sum_univ_two, e0_2p, b_mix_p, W_p, Matrix.cons_val_zero,
    Matrix.cons_val_one, ENNReal.ofReal_one, ENNReal.ofReal_zero, one_mul, zero_mul, zero_add]
  rw [kl_eq_ofReal_of_pos hPW0_pos, kl_eq_ofReal_of_pos hP'W0_pos, kl_eq_ofReal_of_pos hP'W1_pos]
  rw [← ENNReal.ofReal_mul hhalf, ← ENNReal.ofReal_mul hhalf,
      ← ENNReal.ofReal_add hnn0 (mul_nonneg hhalf hnn1),
      ← ENNReal.ofReal_add (add_nonneg hnn0 (mul_nonneg hhalf hnn1)) (mul_nonneg hhalf hnn2)]

private lemma fVI_mixed_ge_eight :
    ENNReal.ofReal 8 ≤ fVI 1 (1 / 64) P1_p P2_p W_p e0_2p b_mix_p := by
  unfold fVI
  refine le_iInf fun Q => le_iInf fun Qt => le_iInf fun hQ => le_iInf fun hQt =>
    le_iInf fun hfeas => ?_
  set q0 : ℝ := Q 0 0
  set q1 : ℝ := Qt 0 1
  set q2 : ℝ := Qt 1 1 + Qt 1 2
  have he1 := eps_pos
  have he2 := eps_le_one_eighth
  have hconstr_ge : ENNReal.ofReal (1 / 16 - (q0 + q1 / 2 + q2 / 2)) ≤
      constraintVal 1 e0_2p b_mix_p W_p Q Qt := by
    unfold constraintVal
    refine le_iInf fun Pt => le_iInf fun hPt => ?_
    rw [weightedDiv_mix_eq_ofReal Q Qt hQ hQt Pt Pt hPt hPt]
    apply ENNReal.ofReal_le_ofReal
    have hPtW0_mem := outDist_mem_probSimplex_p hPt W0_p_isChannel
    have hPtW1_mem := outDist_mem_probSimplex_p hPt W1_p_isChannel
    have hPtW0_pos := outDist_pos_of_channel_pos hPt W0_p_pos
    have hPtW1_pos := outDist_pos_of_channel_pos hPt W1_p_pos
    have hb0 := kl_sum_ge_constraint (hQ 0) hPtW0_mem hPtW0_pos ({0} : Finset (Fin 3))
    have hb1 := kl_sum_ge_constraint (hQt 0) hPtW0_mem hPtW0_pos ({1} : Finset (Fin 3))
    have hb2 := kl_sum_ge_constraint (hQt 1) hPtW1_mem hPtW1_pos ({1, 2} : Finset (Fin 3))
    simp only [Finset.sum_singleton] at hb0 hb1
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at hb2
    have hr0 : Pt 0 / 4 ≤ outDist Pt W0_p 0 := by
      simp [outDist, W0_p, Fin.sum_univ_three]
      nlinarith [hPt.1 0, hPt.1 1, hPt.1 2]
    have hr1 : Pt 1 / 4 ≤ outDist Pt W0_p 1 := by
      simp [outDist, W0_p, Fin.sum_univ_three]
      nlinarith [hPt.1 0, hPt.1 1, hPt.1 2]
    have hr2 : Pt 2 / 2 ≤ outDist Pt W1_p 1 + outDist Pt W1_p 2 := by
      simp [outDist, W1_p, Fin.sum_univ_three]
      nlinarith [hPt.1 0, hPt.1 1, hPt.1 2]
    have hsumPt : Pt 0 + Pt 1 + Pt 2 = 1 := by
      have := hPt.2; rwa [Fin.sum_univ_three] at this
    linarith [hPt.1 0, hPt.1 1, hPt.1 2]
  have hq_ge : 3 / 64 ≤ q0 + q1 / 2 + q2 / 2 := by
    have h1 := hconstr_ge.trans hfeas
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 64)).mp h1
    linarith
  rw [weightedDiv_mix_eq_ofReal Q Qt hQ hQt P2_p P1_p P2_p_mem P1_p_mem]
  apply ENNReal.ofReal_le_ofReal
  have hP2W0_mem := outDist_mem_probSimplex_p P2_p_mem W0_p_isChannel
  have hP1W0_mem := outDist_mem_probSimplex_p P1_p_mem W0_p_isChannel
  have hP1W1_mem := outDist_mem_probSimplex_p P1_p_mem W1_p_isChannel
  have hP2W0_pos := outDist_pos_of_channel_pos P2_p_mem W0_p_pos
  have hP1W0_pos := outDist_pos_of_channel_pos P1_p_mem W0_p_pos
  have hP1W1_pos := outDist_pos_of_channel_pos P1_p_mem W1_p_pos
  have ho0 := kl_sum_ge_objective (hQ 0) hP2W0_mem hP2W0_pos ({0} : Finset (Fin 3))
  have ho1 := kl_sum_ge_objective (hQt 0) hP1W0_mem hP1W0_pos ({1} : Finset (Fin 3))
  have ho2 := kl_sum_ge_objective (hQt 1) hP1W1_mem hP1W1_pos ({1, 2} : Finset (Fin 3))
  simp only [Finset.sum_singleton] at ho0 ho1
  rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at ho2
  have hP2W0_0 : outDist P2_p W0_p 0 ≤ 3 * eps := by
    simp [outDist, P2_p, W0_p, Fin.sum_univ_three]
    nlinarith
  have hP1W0_1 : outDist P1_p W0_p 1 ≤ 3 * eps := by
    simp [outDist, P1_p, W0_p, Fin.sum_univ_three]
    nlinarith
  have hP1W1_12 : outDist P1_p W1_p 1 + outDist P1_p W1_p 2 ≤ 3 * eps := by
    simp [outDist, P1_p, W1_p, Fin.sum_univ_three]
    nlinarith
  have hexp_pos : 0 < Real.exp 255 := Real.exp_pos 255
  have hE := exp_255_mul_three_eps_le_one
  have hm0 : Real.exp 255 * outDist P2_p W0_p 0 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hP2W0_0 hexp_pos.le).trans hE
  have hm1 : Real.exp 255 * outDist P1_p W0_p 1 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hP1W0_1 hexp_pos.le).trans hE
  have hm2 : Real.exp 255 * (outDist P1_p W1_p 1 + outDist P1_p W1_p 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hP1W1_12 hexp_pos.le).trans hE
  linarith

private lemma det_eq_e0_or_e1_p {v : Fin 2 → ℝ}
    (hv : v ∈ probSimplex 2) (hdet : IsDeterministic v) :
    v = e0_2p ∨ v = e1_2p := by
  obtain ⟨j, hj⟩ := hdet
  have hsum : v 0 + v 1 = 1 := by
    have := hv.2; rwa [Fin.sum_univ_two] at this
  fin_cases j
  · have hj0 : v 0 = 1 := hj
    left
    funext i
    fin_cases i
    · simpa [e0_2p] using hj0
    · simp [e0_2p]; linarith
  · have hj1 : v 1 = 1 := hj
    right
    funext i
    fin_cases i
    · simp [e1_2p]; linarith
    · simpa [e1_2p] using hj1

private lemma fVI_le_of_feasible_p {K M L : ℕ} {α lam : ℝ}
    {P1 P2 : Fin M → ℝ} {W : Fin K → Fin M → Fin L → ℝ} {a b : Fin K → ℝ}
    (Q Qt : Fin K → Fin L → ℝ)
    (hQ : ∀ k, Q k ∈ probSimplex L) (hQt : ∀ k, Qt k ∈ probSimplex L)
    (Pt : Fin M → ℝ) (hPt : Pt ∈ probSimplex M)
    (hPt_feas : weightedDiv α a b W Q Qt Pt Pt ≤ ENNReal.ofReal lam) :
    fVI α lam P1 P2 W a b ≤ weightedDiv α a b W Q Qt P2 P1 := by
  have hfeas : constraintVal α a b W Q Qt ≤ ENNReal.ofReal lam := by
    unfold constraintVal
    exact iInf_le_of_le Pt (iInf_le_of_le hPt hPt_feas)
  unfold fVI
  exact iInf_le_of_le Q (iInf_le_of_le Qt (iInf_le_of_le hQ
    (iInf_le_of_le hQt (iInf_le_of_le hfeas le_rfl))))

private lemma log_le_sub_one_of_pos_p {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  have h := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at h
  linarith

private lemma kl_e2W0_le_one (R : Fin 3 → ℝ) (hR0 : eps ≤ R 0) (hR1 : eps ≤ R 1)
    (hR2 : 1 / 2 ≤ R 2) :
    kl (outDist e2_p W0_p) R ≤ ENNReal.ofReal 1 := by
  have he1 := eps_pos
  have he2 := eps_le_one_eighth
  have hRpos : ∀ z : Fin 3, 0 < R z := by
    intro z
    fin_cases z
    · exact lt_of_lt_of_le he1 hR0
    · exact lt_of_lt_of_le he1 hR1
    · exact lt_of_lt_of_le (by norm_num) hR2
  rw [kl_eq_ofReal_of_pos hRpos]
  apply ENNReal.ofReal_le_ofReal
  have hq0 : outDist e2_p W0_p 0 = eps := by simp [outDist, e2_p, W0_p, Fin.sum_univ_three]
  have hq1 : outDist e2_p W0_p 1 = eps := by simp [outDist, e2_p, W0_p, Fin.sum_univ_three]
  have hq2 : outDist e2_p W0_p 2 = 1 - 2 * eps := by simp [outDist, e2_p, W0_p, Fin.sum_univ_three]
  rw [Fin.sum_univ_three, hq0, hq1, hq2]
  have ht0 : eps * Real.log (eps / R 0) ≤ 0 := by
    have hle1 : eps / R 0 ≤ 1 := (div_le_one (hRpos 0)).mpr hR0
    have hlog : Real.log (eps / R 0) ≤ 0 :=
      (log_le_sub_one_of_pos_p (div_pos he1 (hRpos 0))).trans (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos he1.le hlog
  have ht1 : eps * Real.log (eps / R 1) ≤ 0 := by
    have hle1 : eps / R 1 ≤ 1 := (div_le_one (hRpos 1)).mpr hR1
    have hlog : Real.log (eps / R 1) ≤ 0 :=
      (log_le_sub_one_of_pos_p (div_pos he1 (hRpos 1))).trans (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos he1.le hlog
  have ht2 : (1 - 2 * eps) * Real.log ((1 - 2 * eps) / R 2) ≤ 1 := by
    have hpos2 : 0 < 1 - 2 * eps := by linarith
    have hdiv_le : (1 - 2 * eps) / R 2 ≤ 2 := by
      rw [div_le_iff₀ (hRpos 2)]
      linarith
    have hlog : Real.log ((1 - 2 * eps) / R 2) ≤ 1 :=
      (log_le_sub_one_of_pos_p (div_pos hpos2 (hRpos 2))).trans (by linarith)
    nlinarith
  linarith

private lemma fVI_e0_e0_le_two :
    fVI 1 (1 / 64) P1_p P2_p W_p e0_2p e0_2p ≤ ENNReal.ofReal 2 := by
  let Q : Fin 2 → Fin 3 → ℝ := fun k => outDist e2_p (W_p k)
  have hQ : ∀ k, Q k ∈ probSimplex 3 := fun k => outDist_mem_probSimplex_p e2_p_mem (W_p_isChannel k)
  have hle := fVI_le_of_feasible_p (α := 1) (lam := 1 / 64)
    (P1 := P1_p) (P2 := P2_p) (W := W_p) (a := e0_2p) (b := e0_2p)
    Q Q hQ hQ e2_p e2_p_mem (by
      simp [weightedDiv, e0_2p, W_p, Q, kl_self])
  refine hle.trans ?_
  have he1 := eps_pos
  have he2 := eps_le_one_eighth
  have hkl2 : kl (outDist e2_p W0_p) (outDist P2_p W0_p) ≤ ENNReal.ofReal 1 := by
    apply kl_e2W0_le_one
    · simp [outDist, P2_p, W0_p, Fin.sum_univ_three]; nlinarith
    · simp [outDist, P2_p, W0_p, Fin.sum_univ_three]; nlinarith
    · simp [outDist, P2_p, W0_p, Fin.sum_univ_three]; nlinarith
  have hkl1 : kl (outDist e2_p W0_p) (outDist P1_p W0_p) ≤ ENNReal.ofReal 1 := by
    apply kl_e2W0_le_one
    · simp [outDist, P1_p, W0_p, Fin.sum_univ_three]; nlinarith
    · simp [outDist, P1_p, W0_p, Fin.sum_univ_three]; nlinarith
    · simp [outDist, P1_p, W0_p, Fin.sum_univ_three]; nlinarith
  simp only [weightedDiv, Fin.sum_univ_two, e0_2p, W_p, Q, Matrix.cons_val_zero,
    Matrix.cons_val_one, ENNReal.ofReal_one, ENNReal.ofReal_zero, one_mul, zero_mul, add_zero]
  have h2 : ENNReal.ofReal 1 + ENNReal.ofReal 1 = ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [← h2]
  exact add_le_add hkl2 hkl1

private lemma fVI_e0_e1_le_two :
    fVI 1 (1 / 64) P1_p P2_p W_p e0_2p e1_2p ≤ ENNReal.ofReal 2 := by
  let Q : Fin 2 → Fin 3 → ℝ := fun k => outDist P2_p (W_p k)
  have hQ : ∀ k, Q k ∈ probSimplex 3 := fun k => outDist_mem_probSimplex_p P2_p_mem (W_p_isChannel k)
  have hle := fVI_le_of_feasible_p (α := 1) (lam := 1 / 64)
    (P1 := P1_p) (P2 := P2_p) (W := W_p) (a := e0_2p) (b := e1_2p)
    Q Q hQ hQ P2_p P2_p_mem (by
      simp [weightedDiv, e0_2p, e1_2p, W_p, Q, kl_self])
  refine hle.trans ?_
  have h0 : weightedDiv 1 e0_2p e1_2p W_p Q Q P2_p P1_p = 0 := by
    simp [weightedDiv, Fin.sum_univ_two, e0_2p, e1_2p, W_p, Q, outDist_P1_W1_eq_P2_W1,
      kl_self]
  rw [h0]
  exact zero_le

private lemma fVI_e1_e0_le_two :
    fVI 1 (1 / 64) P1_p P2_p W_p e1_2p e0_2p ≤ ENNReal.ofReal 2 := by
  let Q : Fin 2 → Fin 3 → ℝ := fun k => outDist P1_p (W_p k)
  have hQ : ∀ k, Q k ∈ probSimplex 3 := fun k => outDist_mem_probSimplex_p P1_p_mem (W_p_isChannel k)
  have hle := fVI_le_of_feasible_p (α := 1) (lam := 1 / 64)
    (P1 := P1_p) (P2 := P2_p) (W := W_p) (a := e1_2p) (b := e0_2p)
    Q Q hQ hQ P1_p P1_p_mem (by
      simp [weightedDiv, e0_2p, e1_2p, W_p, Q, kl_self])
  refine hle.trans ?_
  have h0 : weightedDiv 1 e1_2p e0_2p W_p Q Q P2_p P1_p = 0 := by
    simp [weightedDiv, Fin.sum_univ_two, e0_2p, e1_2p, W_p, Q, outDist_P1_W1_eq_P2_W1,
      kl_self]
  rw [h0]
  exact zero_le

private lemma fVI_e1_e1_le_two :
    fVI 1 (1 / 64) P1_p P2_p W_p e1_2p e1_2p ≤ ENNReal.ofReal 2 := by
  let Q : Fin 2 → Fin 3 → ℝ := fun k => outDist P1_p (W_p k)
  have hQ : ∀ k, Q k ∈ probSimplex 3 := fun k => outDist_mem_probSimplex_p P1_p_mem (W_p_isChannel k)
  have hle := fVI_le_of_feasible_p (α := 1) (lam := 1 / 64)
    (P1 := P1_p) (P2 := P2_p) (W := W_p) (a := e1_2p) (b := e1_2p)
    Q Q hQ hQ P1_p P1_p_mem (by
      simp [weightedDiv, e1_2p, W_p, Q, kl_self])
  refine hle.trans ?_
  have h0 : weightedDiv 1 e1_2p e1_2p W_p Q Q P2_p P1_p = 0 := by
    simp [weightedDiv, Fin.sum_univ_two, e1_2p, W_p, Q, outDist_P1_W1_eq_P2_W1,
      kl_self]
  rw [h0]
  exact zero_le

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
  intro hconj
  obtain ⟨a, b, ha, hb, hadet, hbdet, hmax⟩ :=
    hconj 2 3 3 (by norm_num) W_p W_p_isChannel W_p_pos V_p (identity_in_VI 3)
      P1_p P2_p P1_p_mem P2_p_mem P1_p_pos P2_p_pos 1 (1 / 64) (by norm_num) (by norm_num)
  have hge : ENNReal.ofReal 8 ≤ fVI 1 (1 / 64) P1_p P2_p W_p a b :=
    fVI_mixed_ge_eight.trans (hmax e0_2p b_mix_p e0_2p_mem b_mix_p_mem)
  have hle : fVI 1 (1 / 64) P1_p P2_p W_p a b ≤ ENNReal.ofReal 2 := by
    rcases det_eq_e0_or_e1_p ha hadet with rfl | rfl <;>
      rcases det_eq_e0_or_e1_p hb hbdet with rfl | rfl
    · exact fVI_e0_e0_le_two
    · exact fVI_e0_e1_le_two
    · exact fVI_e1_e0_le_two
    · exact fVI_e1_e1_le_two
  have hcontra : (8 : ℝ) ≤ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (hge.trans hle)
  norm_num at hcontra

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
  intro hconj
  apply not_conjecture_5_strictly_positive
  intro K M L hK W hW _ V hV P1 P2 hP1 hP2 _ _ α lam hα hlam
  exact hconj K M L hK W hW V hV P1 P2 hP1 hP2 α lam hα.le hlam.le

end Arxiv1903_05819
