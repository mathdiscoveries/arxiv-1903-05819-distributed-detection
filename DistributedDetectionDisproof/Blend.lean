/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DistributedDetectionDisproof.Defs
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Perturbing empirical laws

Mixing toward a common output law can force strict feasibility. The cost of
that perturbation is uniformly bounded when the true output law is positive.
-/

@[expose] public section

namespace Arxiv1903_05819

variable {L : ℕ}

/-- Move a fraction `s` of the way from the row law `Q` to `R`. -/
noncomputable def blend (s : ℝ) (Q R : Fin L → ℝ) : Fin L → ℝ :=
  fun z => (1 - s) * Q z + s * R z

lemma blend_mem {s : ℝ} {Q R : Fin L → ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (hQ : Q ∈ probSimplex L) (hR : R ∈ probSimplex L) :
    blend s Q R ∈ probSimplex L := by
  refine ⟨fun z => add_nonneg (mul_nonneg (sub_nonneg.mpr ht) (hQ.1 z))
    (mul_nonneg hs (hR.1 z)), ?_⟩
  simp only [blend, Finset.sum_add_distrib, ← Finset.mul_sum, hQ.2, hR.2]
  ring

lemma kl_diag (P : Fin L → ℝ) : kl P P = 0 := by
  unfold kl
  rw [ite_eq_left (fun _ h => h)]
  simp

private lemma kl_term_eq (q : ℝ) {p : ℝ} (hp : 0 < p) :
    q * Real.log (q / p) = q * Real.log q - q * Real.log p := by
  by_cases hq : q = 0
  · simp [hq]
  rw [Real.log_div hq hp.ne', mul_sub]

private lemma kl_term_blend {q r p s : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hp : 0 < p)
    (hs : 0 ≤ s) (ht : s ≤ 1) :
    ((1 - s) * q + s * r) * Real.log (((1 - s) * q + s * r) / p) ≤
      (1 - s) * (q * Real.log (q / p)) + s * (r * Real.log (r / p)) := by
  simp only [kl_term_eq _ hp]
  have h := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr hr)
    (sub_nonneg.mpr ht) hs (sub_add_cancel 1 s)
  simp only [smul_eq_mul] at h
  linarith only [h]

/-- Convexity in the first argument, including distributions singular with
respect to the fixed reference measure. -/
lemma kl_blend_le {s : ℝ} {Q R P : Fin L → ℝ} (hs : 0 < s) (ht : s < 1)
    (hQ : Q ∈ probSimplex L) (hR : R ∈ probSimplex L) (hP : ∀ z, 0 ≤ P z) :
    kl (blend s Q R) P ≤ ENNReal.ofReal (1 - s) * kl Q P + ENNReal.ofReal s * kl R P := by
  have hs' : 0 < 1 - s := sub_pos.mpr ht
  by_cases hq : ∀ z, P z = 0 → Q z = 0
  · by_cases hr : ∀ z, P z = 0 → R z = 0
    · have hm : ∀ z, P z = 0 → blend s Q R z = 0 := by
        intro z hz
        simp [blend, hq z hz, hr z hz]
      unfold kl
      rw [ite_eq_left hm, ite_eq_left hq, ite_eq_left hr, ← ENNReal.ofReal_mul hs'.le,
        ← ENNReal.ofReal_mul hs.le]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      rcases (hP z).eq_or_lt with hz | hz
      · simp [hm z hz.symm, hq z hz.symm, hr z hz.symm]
      · exact kl_term_blend (hQ.1 z) (hR.1 z) hz hs.le ht.le
    · have htop : kl R P = ⊤ := ite_eq_right hr
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs).ne', add_top]
      exact le_top
  · have htop : kl Q P = ⊤ := ite_eq_right hq
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs').ne', top_add]
    exact le_top

/-- A bound independent of the trial law. The hypothesis of strict positivity
is required only for the true law in the objective. -/
lemma kl_bound {P : Fin L → ℝ} (hP : ∀ z, 0 < P z) :
    ∃ B : ENNReal, B ≠ ⊤ ∧ ∀ Q ∈ probSimplex L, kl Q P ≤ B := by
  refine ⟨ENNReal.ofReal (∑ z, |Real.log (P z)|), ENNReal.ofReal_ne_top, ?_⟩
  intro Q hQ
  unfold kl
  rw [ite_eq_left (fun z hz => ((hP z).ne' hz).elim)]
  apply ENNReal.ofReal_le_ofReal
  refine Finset.sum_le_sum fun z hz => ?_
  have hq : Q z ≤ 1 := (Finset.single_le_sum (fun i _ => hQ.1 i) hz).trans_eq hQ.2
  rw [kl_term_eq _ (hP z), sub_eq_add_neg, ← mul_neg]
  calc
    _ ≤ 0 + 1 * |Real.log (P z)| :=
      add_le_add (Real.mul_log_nonpos (hQ.1 z) hq)
        (mul_le_mul_of_nonneg_left (neg_le_abs _) (hQ.1 z) |>.trans
          (mul_le_mul_of_nonneg_right hq (abs_nonneg _)))
    _ = _ := by simp

end Arxiv1903_05819
