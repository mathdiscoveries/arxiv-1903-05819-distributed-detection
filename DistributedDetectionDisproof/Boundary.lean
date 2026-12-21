/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DistributedDetectionDisproof.Witness
public import DistributedDetectionDisproof.Disproof
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! # The four point masses that defeat boundary allocations -/

@[expose] public section
namespace Arxiv1903_05819

private def letter : Fin 2 → Fin 4 → Fin 3 := ![![0,0,1,2], ![0,1,2,2]]

private def atom (x : Fin 4) : Fin 4 → ℝ := fun i => if i = x then 1 else 0

private lemma atom_mem (x : Fin 4) : atom x ∈ probSimplex 4 := by
  refine ⟨fun i => ?_, by simp [atom]⟩
  unfold atom
  split <;> norm_num

private lemma atom_out (x : Fin 4) (k : Fin 2) :
    outDist (atom x) (compressors k) = compressors k x := by
  funext z
  simp [outDist, atom]

private lemma channel_bound (e : ℝ) (hle : e ≤ 1/1000)
    (a b : Fin 2 → ℝ) (edge : (∃ i, a i = 0) ∨ (∃ i, b i = 0)) :
    ∃ x : Fin 4, ∀ k : Fin 2,
      (a k = 0 ∨ 499/1000 ≤ outDist (testLaw e) (compressors k) (letter k x)) ∧
      (b k = 0 ∨ 499/1000 ≤ outDist (trainLaw e) (compressors k) (letter k x)) := by
  rcases edge with ⟨i,hi⟩ | ⟨i,hi⟩ <;> fin_cases i
  refine ⟨3, ?_⟩; rotate_left
  refine ⟨1, ?_⟩; rotate_left
  refine ⟨2, ?_⟩; rotate_left
  refine ⟨0, ?_⟩; rotate_left
  all_goals
    intro k
    fin_cases k <;> norm_num [outDist, letter, compressors, testLaw, trainLaw,
      Fin.sum_univ_four] at hi ⊢ <;> constructor <;> first | exact Or.inl hi | right; linarith

private lemma atom_cost (k : Fin 2) (x : Fin 4) (R : Fin 3 → ℝ) (hR : ∀ z, 0 < R z)
    (w : ℝ) (hw : w = 0 ∨ 499/1000 ≤ R (letter k x)) :
    ENNReal.ofReal w * kl (compressors k x) R ≤
      ENNReal.ofReal w * ENNReal.ofReal (Real.log (1000/499)) := by
  rcases hw with rfl | h
  · simp
  refine mul_le_mul_right ?_ _
  unfold kl
  rw [if_pos (fun z hz => ((hR z).ne' hz).elim)]
  apply ENNReal.ofReal_le_ofReal
  have hs : ∑ z, compressors k x z * Real.log (compressors k x z / R z) =
      Real.log (1 / R (letter k x)) := by
    rw [Finset.sum_eq_single (letter k x)]
    · simp [compressors, letter]
    · intro z _ hz
      have : compressors k x z = 0 := if_neg (Ne.symm hz)
      simp [this]
    · simp
  rw [hs]
  exact Real.log_le_log (one_div_pos.mpr (hR _)) ((div_le_iff₀ (hR _)).mpr (by linarith))

private lemma point_feasible (e : ℝ) (a b : Fin 2 → ℝ) (x : Fin 4) :
    splitExponent e a b ≤ weightedDiv 1 a b compressors (fun k => compressors k x)
      (fun k => compressors k x) (testLaw e) (trainLaw e) := by
  refine fVI_le_of_feasible_p _ _ (fun k => compressors_channel k x)
    (fun k => compressors_channel k x) (atom x) (atom_mem x) ?_
  simp [weightedDiv, atom_out, kl_self]

theorem split_finite (e : ℝ) (he : 0 < e) (hle : e ≤ 1/1000) (a b : Fin 2 → ℝ) :
    splitExponent e a b < ⊤ := by
  refine lt_of_le_of_lt (point_feasible e a b 0) ?_
  have hkl (P : Fin 4 → ℝ) (hp : ∀ x, 0 < P x) (k : Fin 2) :
      kl (compressors k 0) (outDist P (compressors k)) ≠ ⊤ := by
    unfold kl
    rw [if_pos (fun z hz => ((output_pos hp k z).ne' hz).elim)]
    exact ENNReal.ofReal_ne_top
  apply ENNReal.sum_lt_top.mpr
  intro k _
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr (hkl _ (source_pos e he hle).2 k)),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr (hkl _ (source_pos e he hle).1 k))⟩

theorem boundary_bound (e : ℝ) (he : 0 < e) (hle : e ≤ 1/1000)
    (a b : Fin 2 → ℝ) (ha : a ∈ probSimplex 2) (hb : b ∈ probSimplex 2)
    (edge : (∃ i, a i = 0) ∨ (∃ i, b i = 0)) :
    splitExponent e a b ≤ ENNReal.ofReal (2 * Real.log (1000/499)) ∧
      2 * Real.log (1000/499) < 7/5 := by
  constructor
  · obtain ⟨x,hx⟩ := channel_bound e hle a b edge
    refine (point_feasible e a b x).trans ?_
    let C := ENNReal.ofReal (Real.log (1000/499))
    have one (v : Fin 2 → ℝ) (hv : v ∈ probSimplex 2) : ∑ k, ENNReal.ofReal (v k) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hv.1 k), hv.2, ENNReal.ofReal_one]
    calc
      _ ≤ ∑ k, (ENNReal.ofReal (a k) * C + ENNReal.ofReal (b k) * C) := by
        apply Finset.sum_le_sum
        intro k _
        rw [one_mul]
        exact add_le_add (atom_cost k x _ (output_pos (source_pos e he hle).2 k) _ (hx k).1)
          (atom_cost k x _ (output_pos (source_pos e he hle).1 k) _ (hx k).2)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, one a ha, one b hb,
          one_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num [C, two_mul]
  · have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7/10) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp
    have : Real.log (1000/499) < 7/10 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
    linarith

end Arxiv1903_05819
