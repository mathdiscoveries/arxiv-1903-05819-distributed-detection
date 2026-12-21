/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DistributedDetectionDisproof.Defs
public import DistributedDetectionDisproof.Witness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! # A lower bound at the equal split by two event tilts -/

@[expose] public section

namespace Arxiv1903_05819

private lemma tilt_term (q r t : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hac : r = 0 → q = 0) :
    q * (1 + t) - Real.exp t * r ≤ q * Real.log (q / r) := by
  rcases hq.eq_or_lt with rfl | hq
  · simp [mul_nonneg (Real.exp_pos t).le hr]
  have hr' := lt_of_le_of_ne hr (mt (fun h => hac h.symm) hq.ne')
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.exp t * r / q by positivity)
  rw [Real.log_div (by positivity) hq.ne', Real.log_mul (Real.exp_pos _).ne' hr'.ne',
      Real.log_exp] at h
  rw [Real.log_div hq.ne' hr'.ne']
  have hs := mul_le_mul_of_nonneg_left h hq.le
  rw [mul_sub q (_ / _) 1, mul_div_cancel₀ _ hq.ne'] at hs
  linarith

/-- The event tilt bound holds for either sign of the tilt, even for singular reference laws. -/
theorem kl_event_tilt {L : ℕ} {Q R : Fin L → ℝ} (hQ : Q ∈ probSimplex L)
    (hR : R ∈ probSimplex L) (E : Finset (Fin L)) (t : ℝ) :
    ENNReal.ofReal (t * (∑ z ∈ E, Q z) - (Real.exp t - 1) * (∑ z ∈ E, R z)) ≤ kl Q R := by
  unfold kl
  split
  · rename_i hac
    apply ENNReal.ofReal_le_ofReal
    have hE := Finset.sum_le_sum (s := E) fun z _ =>
      tilt_term (Q z) (R z) t (hQ.1 z) (hR.1 z) (hac z)
    have hEc := Finset.sum_le_sum (s := Eᶜ) fun z _ =>
      tilt_term (Q z) (R z) 0 (hQ.1 z) (hR.1 z) (hac z)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hE
    simp only [Real.exp_zero, one_mul, add_zero, mul_one, Finset.sum_sub_distrib] at hEc
    have hq : ∑ z ∈ E, Q z + ∑ z ∈ Eᶜ, Q z = 1 := by
      rw [Finset.sum_add_sum_compl, hQ.2]
    have hr : ∑ z ∈ E, R z + ∑ z ∈ Eᶜ, R z = 1 := by
      rw [Finset.sum_add_sum_compl, hR.2]
    rw [← Finset.sum_add_sum_compl E]
    linarith
  · exact le_top

private lemma exp_neg_quarter : Real.exp (-(1 / 4)) ≤ 25 / 32 := by
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by norm_num)
  rw [← Real.exp_nat_mul, show (↑(4 : ℕ) : ℝ) * -(1 / 4) = -1 by norm_num]
  exact Real.exp_neg_one_lt_d9.le.trans (by norm_num)

private lemma exp_five : Real.exp 5 < 150 := by
  rw [show (5 : ℝ) = ↑(5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 5).trans_lt (by norm_num)

private lemma add_tilts {u v : ℝ} {a b : ENNReal} (hu : ENNReal.ofReal u ≤ a)
    (hv : ENNReal.ofReal v ≤ b) : ENNReal.ofReal (u + v) ≤ a + b :=
  ENNReal.ofReal_add_le.trans (add_le_add hu hv)

private lemma half_tilt {Q R : Fin 3 → ℝ} (hQ : Q ∈ probSimplex 3)
    (hR : R ∈ probSimplex 3) (z : Fin 3) (t : ℝ) :
    ENNReal.ofReal (1/2 * (t * Q z - (Real.exp t - 1) * R z)) ≤
      ENNReal.ofReal (1/2) * kl Q R := by
  have h := kl_event_tilt hQ hR {z} t
  simp only [Finset.sum_singleton] at h
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
  exact mul_le_mul_of_nonneg_left h bot_le

/-- The four event preimages, in test then training order, are 3, 1, 2, 0. -/
private lemma center_tilt (Q Qt : Fin 2 → Fin 3 → ℝ) (hQ : ∀ k, Q k ∈ probSimplex 3)
    (hQt : ∀ k, Qt k ∈ probSimplex 3) {P P' : Fin 4 → ℝ}
    (hP : P ∈ probSimplex 4) (hP' : P' ∈ probSimplex 4) (t : ℝ) :
    ENNReal.ofReal (t * ((Q 0 2 + Q 1 1 + Qt 0 1 + Qt 1 0) / 2) -
      (Real.exp t - 1) * ((P 3 + P 1 + P' 2 + P' 0) / 2)) ≤
    weightedDiv 1 halves halves compressors Q Qt P P' := by
  have h := add_tilts
    (add_tilts (half_tilt (hQ 0) (output_mem hP 0) 2 t)
               (half_tilt (hQt 0) (output_mem hP' 0) 1 t))
    (add_tilts (half_tilt (hQ 1) (output_mem hP 1) 1 t)
               (half_tilt (hQt 1) (output_mem hP' 1) 0 t))
  simp only [weightedDiv, Fin.sum_univ_two, halves, one_mul]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  apply le_of_eq
  norm_num [outDist, compressors, Fin.sum_univ_four]
  ring

/-- Feasibility forces a uniform amount of mass on the four rare outputs. -/
theorem feasible_event_mass (Q Qt : Fin 2 → Fin 3 → ℝ) (hQ : ∀ k, Q k ∈ probSimplex 3)
    (hQt : ∀ k, Qt k ∈ probSimplex 3)
    (hf : constraintVal 1 halves halves compressors Q Qt ≤ ENNReal.ofReal (1/100)) :
    159/400 ≤ (Q 0 2 + Q 1 1 + Qt 0 1 + Qt 1 0) / 2 := by
  have hc : ENNReal.ofReal (7/64 - ((Q 0 2 + Q 1 1 + Qt 0 1 + Qt 1 0) / 2) / 4) ≤
      constraintVal 1 halves halves compressors Q Qt := by
    refine le_iInf fun P => le_iInf fun hP => ?_
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (center_tilt Q Qt hQ hQt hP hP (-(1/4)))
    have hsum : P 3 + P 1 + P 2 + P 0 = 1 := by
      have h := hP.2
      rw [Fin.sum_univ_four] at h
      linarith
    rw [hsum]
    linarith [exp_neg_quarter]
  have := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1/100)).mp (hc.trans hf)
  linarith

/-- A common objective floor independent of all feasible output laws. -/
private lemma center_floor (e : ℝ) (he : 0 < e) (hle : e ≤ 1/1000)
    (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (159/400 * t - 2 * e * (Real.exp t - 1)) ≤
      splitExponent e halves halves := by
  unfold splitExponent fVI
  refine le_iInf fun Q => le_iInf fun Qt => le_iInf fun hQ => le_iInf fun hQt =>
    le_iInf fun hf => ?_
  have hm := mul_le_mul_of_nonneg_left (feasible_event_mass Q Qt hQ hQt hf) ht
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (center_tilt Q Qt hQ hQt
    (testLaw_mem e he hle) (trainLaw_mem e he hle) t)
  simp [testLaw, trainLaw]
  linarith

/-- The strict comparison is made after taking the infimum. A variable tilt yields
the logarithmic lower bound as the exceptional source masses tend to zero. -/
theorem center_bounds (e : ℝ) (he : 0 < e) (hle : e ≤ 1/1000) :
    ENNReal.ofReal (3379/2000) < splitExponent e halves halves ∧
    ENNReal.ofReal (159/400 * Real.log (1/e) - 2*(1-e)) ≤ splitExponent e halves halves := by
  constructor
  · refine lt_of_lt_of_le ?_ (center_floor e he hle 5 (by norm_num))
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3379/2000)).mpr
    linarith [mul_lt_mul_of_pos_left exp_five he]
  · have hlog : 0 ≤ Real.log (1/e) :=
      Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith))
    have h := center_floor e he hle (Real.log (1/e)) hlog
    rw [Real.exp_log (by positivity : 0 < 1/e)] at h
    have hi : 2 * e * (1/e - 1) = 2 * (1-e) := by
      field_simp
    rwa [hi] at h

end Arxiv1903_05819
