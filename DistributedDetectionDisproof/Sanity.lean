/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DistributedDetectionDisproof
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

/-!
# Sanity Theorems for `DistributedDetectionDisproof` (`Challenge.lean`)

The tests exercise the specification definitions in both directions and supply concrete
inputs satisfying the hypotheses of the compared theorems.
-/

@[expose] public section

namespace Arxiv1903_05819

open scoped BigOperators

/-! ## 1. Hypothesis-Satisfiability Witnesses -/

-- Two of the 11 compared theorems in `Challenge.lean` (`not_conjecture_5_strictly_positive` and
-- `not_conjecture_5`) have zero outer binders; inhabitation witnesses for the remaining 9 appear below.

/-! ## 2. Affirmative and Negative Definition Calibration Tests -/

theorem sanity_probSimplex_pos :
    (![1, 0] : Fin 2 → ℝ) ∈ probSimplex 2 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_two]

theorem sanity_probSimplex_neg :
    (![1, 1] : Fin 2 → ℝ) ∉ probSimplex 2 := by
  rintro ⟨_, hsum⟩
  simp [Fin.sum_univ_two] at hsum

theorem sanity_isDeterministic_pos :
    IsDeterministic (![1, 0] : Fin 2 → ℝ) :=
  ⟨0, by simp⟩

theorem sanity_isDeterministic_neg :
    ¬ IsDeterministic (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
  rintro ⟨j, hj⟩
  fin_cases j <;> simp at hj

theorem sanity_isChannel_pos :
    IsChannel (fun x z : Fin 2 => if x = z then (1 : ℝ) else 0) := by
  intro x
  refine ⟨fun z => ?_, ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp

theorem sanity_isChannel_neg :
    ¬ IsChannel (fun _ _ : Fin 2 => (0 : ℝ)) := by
  intro h
  have hsum := (h 0).2
  simp at hsum

theorem sanity_inVI_pos :
    InVI (fun x z : Fin 2 => if x = z then (1 : ℝ) else 0) :=
  ⟨sanity_isChannel_pos, fun z => ⟨z, by simp⟩⟩

theorem sanity_inVI_neg :
    ¬ InVI (fun _ _ : Fin 2 => (1 / 2 : ℝ)) := by
  rintro ⟨_, hsurj⟩
  obtain ⟨x, hx⟩ := hsurj 0
  norm_num at hx

theorem sanity_outDist_pos :
    outDist (![1, 0] : Fin 2 → ℝ) (fun x z : Fin 2 => if x = z then (1 : ℝ) else 0) 0 = 1 := by
  simp [outDist]

theorem sanity_outDist_neg :
    outDist (![1, 0] : Fin 2 → ℝ) (fun x z : Fin 2 => if x = z then (1 : ℝ) else 0) 1 ≠ 1 := by
  simp [outDist]

theorem sanity_kl_pos :
    kl (![1, 0] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ) = 0 := by
  unfold kl
  rw [if_pos (fun _ h => h)]
  have hsum : ∑ z : Fin 2, (![1, 0] : Fin 2 → ℝ) z * Real.log ((![1, 0] : Fin 2 → ℝ) z / (![1, 0] : Fin 2 → ℝ) z) = 0 := by
    simp
  rw [hsum, ENNReal.ofReal_zero]

theorem sanity_kl_neg :
    kl (![1, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
  unfold kl
  have hnot : ¬ (∀ z : Fin 2, (![0, 1] : Fin 2 → ℝ) z = 0 → (![1, 0] : Fin 2 → ℝ) z = 0) := by
    intro h
    have h0 := h 0 (by simp)
    simp at h0
  simp only [hnot, ↓reduceIte]
  exact ENNReal.top_ne_zero

theorem sanity_weightedDiv_pos :
    weightedDiv 1 (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ)
      (fun (_ : Fin 1) (x z : Fin 1) => if x = z then (1 : ℝ) else 0)
      (fun _ => (![1] : Fin 1 → ℝ)) (fun _ => (![1] : Fin 1 → ℝ))
      (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) = 0 := by
  have hout : outDist (![1] : Fin 1 → ℝ) (fun x z : Fin 1 => if x = z then (1 : ℝ) else 0) =
      (![1] : Fin 1 → ℝ) := by
    funext z; fin_cases z; simp [outDist]
  have hkl : kl (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) = 0 := by
    unfold kl
    rw [if_pos (fun _ h => h)]
    simp
  simp [weightedDiv, hout, hkl]

theorem sanity_weightedDiv_neg :
    weightedDiv 1 (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ)
      (fun (_ : Fin 1) (x z : Fin 2) => if x = z then (1 : ℝ) else 0)
      (fun _ => (![1, 0] : Fin 2 → ℝ)) (fun _ => (![1, 0] : Fin 2 → ℝ))
      (![0, 1] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
  have hout : outDist (![0, 1] : Fin 2 → ℝ) (fun x z : Fin 2 => if x = z then (1 : ℝ) else 0) =
      (![0, 1] : Fin 2 → ℝ) := by
    funext z; fin_cases z <;> simp [outDist]
  have hkl_top : kl (![1, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) = ⊤ := by
    unfold kl
    have hnot : ¬ (∀ z : Fin 2, (![0, 1] : Fin 2 → ℝ) z = 0 → (![1, 0] : Fin 2 → ℝ) z = 0) := by
      intro h; have h0 := h 0 (by simp); simp at h0
    simp only [hnot, ↓reduceIte]
  simp [weightedDiv, hout, hkl_top]

theorem sanity_constraintVal_pos :
    constraintVal 1 (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ)
      (fun (_ : Fin 1) (x z : Fin 1) => if x = z then (1 : ℝ) else 0)
      (fun _ => (![1] : Fin 1 → ℝ)) (fun _ => (![1] : Fin 1 → ℝ)) = 0 := by
  refine le_antisymm ?_ zero_le
  unfold constraintVal
  have hmem : (![1] : Fin 1 → ℝ) ∈ probSimplex 1 := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i; norm_num
    · simp
  exact iInf_le_of_le (![1] : Fin 1 → ℝ) (iInf_le_of_le hmem sanity_weightedDiv_pos.le)

theorem sanity_constraintVal_neg :
    constraintVal 1 (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ)
      (fun (_ : Fin 1) (_ : Fin 1) => (![1, 0] : Fin 2 → ℝ))
      (fun _ => (![0, 1] : Fin 2 → ℝ)) (fun _ => (![0, 1] : Fin 2 → ℝ)) ≠ 0 := by
  intro h0
  have htop : constraintVal 1 (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ)
      (fun (_ : Fin 1) (_ : Fin 1) => (![1, 0] : Fin 2 → ℝ))
      (fun _ => (![0, 1] : Fin 2 → ℝ)) (fun _ => (![0, 1] : Fin 2 → ℝ)) = ⊤ := by
    unfold constraintVal
    rw [eq_top_iff]
    refine le_iInf fun Pt => le_iInf fun hPt => ?_
    have hPt0 : Pt 0 = 1 := by simpa [Fin.sum_univ_one] using hPt.2
    have hout : outDist Pt (fun (_ : Fin 1) => (![1, 0] : Fin 2 → ℝ)) = (![1, 0] : Fin 2 → ℝ) := by
      funext z; fin_cases z <;> simp [outDist, hPt0]
    have hkl : kl (![0, 1] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ) = ⊤ := by
      unfold kl
      have hnot : ¬ (∀ z : Fin 2, (![1, 0] : Fin 2 → ℝ) z = 0 → (![0, 1] : Fin 2 → ℝ) z = 0) := by
        intro h; have h1 := h 1 (by simp); simp at h1
      simp only [hnot, ↓reduceIte]
    simp [weightedDiv, hout, hkl]
  rw [htop] at h0
  exact ENNReal.top_ne_zero h0

theorem sanity_fVI_pos :
    fVI 1 0 (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ)
      (fun (_ : Fin 1) (x z : Fin 1) => if x = z then (1 : ℝ) else 0)
      (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) = 0 := by
  refine le_antisymm ?_ zero_le
  unfold fVI
  have hmem : (![1] : Fin 1 → ℝ) ∈ probSimplex 1 := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i; norm_num
    · simp
  refine iInf_le_of_le (fun _ => (![1] : Fin 1 → ℝ)) (iInf_le_of_le (fun _ => (![1] : Fin 1 → ℝ))
    (iInf_le_of_le (fun _ => hmem) (iInf_le_of_le (fun _ => hmem)
      (iInf_le_of_le (by rw [sanity_constraintVal_pos]; exact zero_le)
        sanity_weightedDiv_pos.le))))

theorem sanity_fVI_neg :
    fVI 1 0 (![1, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ)
      (fun (_ : Fin 1) (x z : Fin 2) => if x = z then (1 : ℝ) else 0)
      (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) ≠ 0 := by
  intro h0
  have htop : fVI 1 0 (![1, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ)
      (fun (_ : Fin 1) (x z : Fin 2) => if x = z then (1 : ℝ) else 0)
      (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) = ⊤ := by
    unfold fVI
    rw [eq_top_iff]
    refine le_iInf fun Q => le_iInf fun Qt => le_iInf fun hQ => le_iInf fun hQt =>
      le_iInf fun hfeas => ?_
    have hout : ∀ P : Fin 2 → ℝ, outDist P (fun x z : Fin 2 => if x = z then (1 : ℝ) else 0) = P :=
      fun P => by funext z; fin_cases z <;> simp [outDist]
    by_cases hq0 : Q 0 0 = 0
    · by_cases hqt1 : Qt 0 1 = 0
      · exfalso
        have hq1 : Q 0 1 = 1 := by
          have := (hQ 0).2; rw [Fin.sum_univ_two, hq0, zero_add] at this; exact this
        have hqt0 : Qt 0 0 = 1 := by
          have := (hQt 0).2; rw [Fin.sum_univ_two, hqt1, add_zero] at this; exact this
        have hge1 : ENNReal.ofReal 1 ≤ constraintVal 1 (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ)
            (fun (_ : Fin 1) (x z : Fin 2) => if x = z then (1 : ℝ) else 0) Q Qt := by
          unfold constraintVal
          refine le_iInf fun Pt => le_iInf fun hPt => ?_
          by_cases hp0 : Pt 0 = 0
          · have hkl : kl (Qt 0) Pt = ⊤ := by
              unfold kl
              have hnot : ¬ (∀ z : Fin 2, Pt z = 0 → Qt 0 z = 0) := by
                intro h; have := h 0 hp0; linarith
              simp only [hnot, ↓reduceIte]
            simp [weightedDiv, hout, hkl]
          · by_cases hp1 : Pt 1 = 0
            · have hkl : kl (Q 0) Pt = ⊤ := by
                unfold kl
                have hnot : ¬ (∀ z : Fin 2, Pt z = 0 → Q 0 z = 0) := by
                  intro h; have := h 1 hp1; linarith
                simp only [hnot, ↓reduceIte]
              simp [weightedDiv, hout, hkl]
            · have hp0pos : 0 < Pt 0 := lt_of_le_of_ne (hPt.1 0) (Ne.symm hp0)
              have hp1pos : 0 < Pt 1 := lt_of_le_of_ne (hPt.1 1) (Ne.symm hp1)
              have hPtpos : ∀ z : Fin 2, 0 < Pt z := fun z => by fin_cases z <;> assumption
              have hklQ : kl (Q 0) Pt = ENNReal.ofReal (-Real.log (Pt 1)) := by
                unfold kl
                rw [if_pos (fun z hz => absurd hz (hPtpos z).ne')]
                simp [Fin.sum_univ_two, hq0, hq1, one_div, Real.log_inv]
              have hklQt : kl (Qt 0) Pt = ENNReal.ofReal (-Real.log (Pt 0)) := by
                unfold kl
                rw [if_pos (fun z hz => absurd hz (hPtpos z).ne')]
                simp [Fin.sum_univ_two, hqt0, hqt1, one_div, Real.log_inv]
              have hlog0 : Real.log (Pt 0) ≤ Pt 0 - 1 := by
                have := Real.add_one_le_exp (Real.log (Pt 0)); rw [Real.exp_log hp0pos] at this; linarith
              have hlog1 : Real.log (Pt 1) ≤ Pt 1 - 1 := by
                have := Real.add_one_le_exp (Real.log (Pt 1)); rw [Real.exp_log hp1pos] at this; linarith
              have hsumPt : Pt 0 + Pt 1 = 1 := by have := hPt.2; rwa [Fin.sum_univ_two] at this
              have hnn0 : 0 ≤ -Real.log (Pt 0) := by linarith [hPt.1 1]
              have hnn1 : 0 ≤ -Real.log (Pt 1) := by linarith [hPt.1 0]
              simp only [weightedDiv, Fin.sum_univ_one, Matrix.cons_val_zero, hout,
                one_mul, ENNReal.ofReal_one, hklQ, hklQt]
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hnn1 hnn0]
              exact ENNReal.ofReal_le_ofReal (by linarith)
        have h10 : ENNReal.ofReal 1 ≤ ENNReal.ofReal 0 := hge1.trans hfeas
        have hcontra : (1 : ℝ) ≤ 0 := (ENNReal.ofReal_le_ofReal_iff (le_refl (0 : ℝ))).mp h10
        linarith
      · have hkl : kl (Qt 0) (![1, 0] : Fin 2 → ℝ) = ⊤ := by
          unfold kl
          have hnot : ¬ (∀ z : Fin 2, (![1, 0] : Fin 2 → ℝ) z = 0 → Qt 0 z = 0) := by
            intro h; exact hqt1 (h 1 (by simp))
          simp only [hnot, ↓reduceIte]
        simp [weightedDiv, hout, hkl]
    · have hkl : kl (Q 0) (![0, 1] : Fin 2 → ℝ) = ⊤ := by
        unfold kl
        have hnot : ¬ (∀ z : Fin 2, (![0, 1] : Fin 2 → ℝ) z = 0 → Q 0 z = 0) := by
          intro h; exact hq0 (h 0 (by simp))
        simp only [hnot, ↓reduceIte]
      simp [weightedDiv, hout, hkl]
  rw [htop] at h0
  exact ENNReal.top_ne_zero h0


theorem sanity_compressors_pos : compressors 0 2 1 = 1 := by norm_num [compressors]
theorem sanity_compressors_neg : compressors 1 2 1 ≠ 1 := by norm_num [compressors]
theorem sanity_trainLaw_pos : trainLaw (1/1000) 1 = 499/1000 := by norm_num [trainLaw]
theorem sanity_trainLaw_neg : trainLaw (1/1000) 0 ≠ 499/1000 := by norm_num [trainLaw]
theorem sanity_testLaw_pos : testLaw (1/1000) 0 = 499/1000 := by norm_num [testLaw]
theorem sanity_testLaw_neg : testLaw (1/1000) 1 ≠ 499/1000 := by norm_num [testLaw]
theorem sanity_halves_pos : halves 1 = 1/2 := rfl
theorem sanity_halves_neg : halves 0 ≠ 1 := by norm_num [halves]
theorem sanity_splitExponent_pos :
    ENNReal.ofReal (3379/2000) < splitExponent (1/1000) halves halves :=
  (center_bounds _ (by norm_num) le_rfl).1
theorem sanity_splitExponent_neg : splitExponent (1/1000) halves halves ≠ ⊤ :=
  (split_finite _ (by norm_num) le_rfl _ _).ne

theorem witness_compressor_data :
    ∃ (e : ℝ) (_ : 0 < e) (_ : e ≤ 1/1000), True :=
  ⟨1/1000, by norm_num, le_rfl, trivial⟩

theorem witness_center_bounds :
    ∃ (e : ℝ) (_ : 0 < e) (_ : e ≤ 1/1000), True := witness_compressor_data

theorem witness_both_split :
    ∃ (e : ℝ) (_ : 0 < e) (_ : e ≤ 1/1000), True := witness_compressor_data

theorem witness_split_finite :
    ∃ (e : ℝ) (_ : 0 < e) (_ : e ≤ 1/1000) (_ _ : Fin 2 → ℝ), True :=
  ⟨1/1000, by norm_num, le_rfl, halves, halves, trivial⟩

theorem witness_boundary_bound :
    ∃ (e : ℝ) (_ : 0 < e) (_ : e ≤ 1/1000) (a b : Fin 2 → ℝ)
      (_ : a ∈ probSimplex 2) (_ : b ∈ probSimplex 2)
      (_ : (∃ i, a i = 0) ∨ (∃ i, b i = 0)), True :=
  ⟨1/1000, by norm_num, le_rfl, ![1,0], halves, sanity_probSimplex_pos, halves_mem,
    Or.inl ⟨1,rfl⟩, trivial⟩

theorem witness_growing_gap : ∃ (_ : ℝ), True := ⟨1,trivial⟩

theorem witness_kl_event_tilt :
    ∃ (L : ℕ) (Q R : Fin L → ℝ) (_ : Q ∈ probSimplex L) (_ : R ∈ probSimplex L)
      (_ : Finset (Fin L)) (_ : ℝ), True :=
  ⟨2, halves, halves, halves_mem, halves_mem, {0}, -1/4, trivial⟩

theorem witness_fVI_attains :
    ∃ (P1 P2 : Fin 4 → ℝ) (W : Fin 2 → Fin 4 → Fin 3 → ℝ)
      (_ : ∀ k, IsChannel (W k)) (_ : ∀ k z, 0 < outDist P1 (W k) z)
      (_ : ∀ k z, 0 < outDist P2 (W k) z), True :=
  ⟨trainLaw (1/1000), testLaw (1/1000), compressors, compressors_channel,
    output_pos (source_pos _ (by norm_num) le_rfl).1,
    output_pos (source_pos _ (by norm_num) le_rfl).2, trivial⟩

theorem witness_feasible_event_mass :
    ∃ (Q Qt : Fin 2 → Fin 3 → ℝ) (_ : ∀ k, Q k ∈ probSimplex 3)
      (_ : ∀ k, Qt k ∈ probSimplex 3)
      (_ : constraintVal 1 halves halves compressors Q Qt ≤ ENNReal.ofReal (1/100)), True := by
  let P := trainLaw (1/1000)
  have hP : P ∈ probSimplex 4 := trainLaw_mem _ (by norm_num) le_rfl
  refine ⟨_, _, output_mem hP, output_mem hP, ?_, trivial⟩
  exact iInf_le_of_le P (iInf_le_of_le hP (by simp [weightedDiv, kl_self]))

end Arxiv1903_05819
