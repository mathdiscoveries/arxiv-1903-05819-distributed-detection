/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DistributedDetectionDisproof.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! # Full-support sources and deterministic onto compressors -/

@[expose] public section

namespace Arxiv1903_05819

theorem compressors_channel : ∀ k, IsChannel (compressors k) := by
  intro k x
  constructor
  · intro z
    unfold compressors
    split <;> norm_num
  · fin_cases k <;> fin_cases x <;> norm_num [compressors, Fin.sum_univ_three]

theorem compressors_onto (k : Fin 2) :
    InVI (compressors k) ∧ ∀ x, IsDeterministic (compressors k x) := by
  refine ⟨⟨compressors_channel k, ?_⟩, ?_⟩
  · intro z
    fin_cases k <;> fin_cases z
    · exact ⟨0, by simp [compressors]⟩
    · exact ⟨2, by simp [compressors]⟩
    · exact ⟨3, by simp [compressors]⟩
    · exact ⟨0, by simp [compressors]⟩
    · exact ⟨1, by simp [compressors]⟩
    · exact ⟨3, by simp [compressors]⟩
  · intro x
    exact ⟨(![![0,0,1,2], ![0,1,2,2]] : Fin 2 → Fin 4 → Fin 3) k x, if_pos rfl⟩

theorem halves_mem : halves ∈ probSimplex 2 :=
  ⟨fun _ => by norm_num [halves], by norm_num [halves, Fin.sum_univ_two]⟩

theorem source_pos (e : ℝ) (he : 0 < e) (hle : e ≤ 1/1000) :
    (∀ x, 0 < trainLaw e x) ∧ (∀ x, 0 < testLaw e x) := by
  constructor <;> intro x <;> fin_cases x <;> simp [trainLaw, testLaw] <;> linarith

theorem trainLaw_mem (e : ℝ) (he : 0 < e) (hle : e ≤ 1/1000) :
    trainLaw e ∈ probSimplex 4 :=
  ⟨fun x => ((source_pos e he hle).1 x).le, by simp [trainLaw, Fin.sum_univ_four]; ring⟩

theorem testLaw_mem (e : ℝ) (he : 0 < e) (hle : e ≤ 1/1000) :
    testLaw e ∈ probSimplex 4 :=
  ⟨fun x => ((source_pos e he hle).2 x).le, by simp [testLaw, Fin.sum_univ_four]; ring⟩

theorem output_mem {P : Fin 4 → ℝ} (hP : P ∈ probSimplex 4) (k : Fin 2) :
    outDist P (compressors k) ∈ probSimplex 3 := by
  have hW := compressors_channel k
  refine ⟨fun z => Finset.sum_nonneg (fun x _ => mul_nonneg (hP.1 x) ((hW x).1 z)), ?_⟩
  simp only [outDist]
  rw [Finset.sum_comm]
  have h1 : ∀ x : Fin 4, ∑ z : Fin 3, P x * compressors k x z = P x := fun x => by
    rw [← Finset.mul_sum, (hW x).2, mul_one]
  simp_rw [h1]
  exact hP.2

theorem output_pos {P : Fin 4 → ℝ} (hP : ∀ x, 0 < P x) (k : Fin 2) (z : Fin 3) :
    0 < outDist P (compressors k) z := by
  obtain ⟨x, hx⟩ := (compressors_onto k).1.2 z
  have h := Finset.single_le_sum
    (f := fun i => P i * compressors k i z)
    (fun i _ => mul_nonneg (hP i).le ((compressors_channel k i).1 z))
    (Finset.mem_univ x)
  rw [hx, mul_one] at h
  exact (hP x).trans_le h

end Arxiv1903_05819
