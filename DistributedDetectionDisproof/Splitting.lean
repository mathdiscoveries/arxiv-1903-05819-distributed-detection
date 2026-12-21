/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DistributedDetectionDisproof.Attainment
public import DistributedDetectionDisproof.Boundary
public import DistributedDetectionDisproof.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-! # Interior maximizers and separation from the entire boundary -/

@[expose] public section
namespace Arxiv1903_05819

/-- Full support belongs to the sources, while the channels are deterministic and onto. -/
theorem compressor_data (e : ℝ) (he : 0 < e) (hle : e ≤ 1/1000) :
    trainLaw e ∈ probSimplex 4 ∧ testLaw e ∈ probSimplex 4 ∧
    (∀ x, 0 < trainLaw e x) ∧ (∀ x, 0 < testLaw e x) ∧
    halves ∈ probSimplex 2 ∧
    ∀ k, InVI (compressors k) ∧ ∀ x, IsDeterministic (compressors k x) :=
  ⟨trainLaw_mem e he hle, testLaw_mem e he hle, (source_pos e he hle).1,
    (source_pos e he hle).2, halves_mem, compressors_onto⟩

/-- An optimal allocation exists. Every optimum uses both maps on both sequences. -/
theorem both_split (e : ℝ) (he : 0 < e) (hle : e ≤ 1/1000) :
    (∃ a b, a ∈ probSimplex 2 ∧ b ∈ probSimplex 2 ∧
      ∀ c d, c ∈ probSimplex 2 → d ∈ probSimplex 2 →
        splitExponent e c d ≤ splitExponent e a b) ∧
    ∀ a b, a ∈ probSimplex 2 → b ∈ probSimplex 2 →
      (∀ c d, c ∈ probSimplex 2 → d ∈ probSimplex 2 →
        splitExponent e c d ≤ splitExponent e a b) →
      (∀ k, 0 < a k) ∧ (∀ k, 0 < b k) := by
  refine ⟨fVI_attains compressors_channel (output_pos (source_pos e he hle).1)
    (output_pos (source_pos e he hle).2), ?_⟩
  intro a b ha hb hmax
  have interior : ¬ ((∃ i, a i = 0) ∨ (∃ i, b i = 0)) := by
    intro edge
    obtain ⟨hu,hc⟩ := boundary_bound e he hle a b ha hb edge
    have h := (center_bounds e he hle).1.trans_le
      ((hmax halves halves halves_mem halves_mem).trans hu)
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal (by linarith))) h
  exact ⟨fun i => lt_of_le_of_ne (ha.1 i) (fun h => interior (.inl ⟨i,h.symm⟩)),
    fun i => lt_of_le_of_ne (hb.1 i) (fun h => interior (.inr ⟨i,h.symm⟩))⟩

/-- A single threshold works for all boundary allocations simultaneously. -/
theorem growing_gap (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
      ∀ a b, a ∈ probSimplex 2 → b ∈ probSimplex 2 →
        ((∃ i, a i = 0) ∨ (∃ i, b i = 0)) →
        B < (splitExponent e halves halves).toReal - (splitExponent e a b).toReal := by
  let u := (B + 4) * 400 / 159
  refine ⟨min (1/1000) (Real.exp (-u)), lt_min (by norm_num) (Real.exp_pos _),
    min_le_left _ _, ?_⟩
  intro e he hδ a b ha hb edge
  obtain ⟨hle, hsmall⟩ := le_min_iff.mp hδ
  have hh := (Real.log_le_iff_le_exp he).mpr hsmall
  have hl : u ≤ Real.log (1/e) := by rw [one_div, Real.log_inv]; linarith
  obtain ⟨hu,hc⟩ := boundary_bound e he hle a b ha hb edge
  have hub := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1000/499)))] at hub
  have hf := split_finite e he hle halves halves
  have hlb := ENNReal.toReal_mono hf.ne (center_bounds e he hle).2
  rw [ENNReal.toReal_ofReal'] at hlb
  have hr := (le_max_left _ _).trans hlb
  unfold u at hl
  linarith

end Arxiv1903_05819
