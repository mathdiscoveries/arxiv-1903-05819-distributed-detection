/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DistributedDetectionDisproof.Blend
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Existence of an optimal allocation

Work directly with both infima in Equation (25). For each strict upper bound
on the value, choose a trial pair with objective below the bound. A small
mixture towards the output of an approximate common source gives constraint
slack. Repair unused rows to keep every individual divergence finite, so the
same trial pair works for nearby allocations even on the boundary.
-/

@[expose] public section

namespace Arxiv1903_05819

open Filter Topology
open scoped ENNReal

variable {K M L : ℕ} {W : Fin K → Fin M → Fin L → ℝ}
  {P1 P2 : Fin M → ℝ} {a b : Fin K → ℝ} {Q U : Fin K → Fin L → ℝ}

private lemma common_output_mem {T : Fin M → ℝ} (hT : T ∈ probSimplex M)
    (hW : ∀ k, IsChannel (W k)) (k : Fin K) :
    outDist T (W k) ∈ probSimplex L := by
  refine ⟨fun z => Finset.sum_nonneg fun x _ =>
    mul_nonneg (hT.1 x) ((hW k x).1 z), ?_⟩
  unfold outDist
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, fun x => (hW k x).2, mul_one, hT.2]

/-- The domination is independent of the trial rows and hence of the
approximate common source chosen after the mixing fraction. -/
private lemma objective_bound (a b : Fin K → ℝ)
    (h1 : ∀ k z, 0 < outDist P1 (W k) z) (h2 : ∀ k z, 0 < outDist P2 (W k) z) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ Q U : Fin K → Fin L → ℝ,
      (∀ k, Q k ∈ probSimplex L) → (∀ k, U k ∈ probSimplex L) →
      weightedDiv 1 a b W Q U P2 P1 ≤ B := by
  choose B1 hB1 hb1 using fun k => kl_bound (h1 k)
  choose B2 hB2 hb2 using fun k => kl_bound (h2 k)
  refine ⟨∑ k, (ENNReal.ofReal (a k) * B2 k + ENNReal.ofReal (1 * b k) * B1 k),
    ENNReal.sum_ne_top.mpr fun k _ => ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hB2 k),
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hB1 k)⟩, ?_⟩
  intro Q U hQ hU
  exact Finset.sum_le_sum fun k _ =>
    add_le_add (mul_le_mul_of_nonneg_left (hb2 k _ (hQ k)) bot_le)
      (mul_le_mul_of_nonneg_left (hb1 k _ (hU k)) bot_le)

private lemma weighted_blend_le {s : ℝ} {R : Fin K → Fin L → ℝ}
    (hs : 0 < s) (ht : s < 1) (hQ : ∀ k, Q k ∈ probSimplex L)
    (hU : ∀ k, U k ∈ probSimplex L) (hR : ∀ k, R k ∈ probSimplex L)
    (h1 : ∀ k z, 0 ≤ outDist P1 (W k) z) (h2 : ∀ k z, 0 ≤ outDist P2 (W k) z) :
    weightedDiv 1 a b W (fun k => blend s (Q k) (R k))
        (fun k => blend s (U k) (R k)) P2 P1 ≤
      ENNReal.ofReal (1 - s) * weightedDiv 1 a b W Q U P2 P1 +
      ENNReal.ofReal s * weightedDiv 1 a b W R R P2 P1 := by
  unfold weightedDiv
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hq := kl_blend_le hs ht (hQ k) (hR k) (h2 k)
  have hu := kl_blend_le hs ht (hU k) (hR k) (h1 k)
  rw [mul_add, mul_add, add_add_add_comm]
  apply add_le_add
  · rw [mul_left_comm, mul_left_comm (ENNReal.ofReal s), ← mul_add]
    exact mul_le_mul_of_nonneg_left hq bot_le
  · rw [mul_left_comm, mul_left_comm (ENNReal.ofReal s), ← mul_add]
    exact mul_le_mul_of_nonneg_left hu bot_le

/-- Reset rows with zero coefficient. Neither weighted sum sees the
replacement, but it removes a possible discontinuity at zero times infinity. -/
private lemma fill_unused {R : Fin K → Fin L → ℝ}
    (hQ : ∀ k, Q k ∈ probSimplex L) (hR : ∀ k, R k ∈ probSimplex L)
    (hfin : ∀ k, ENNReal.ofReal (a k) * kl (Q k) (R k) ≠ ⊤) :
    ∃ Q' : Fin K → Fin L → ℝ, (∀ k, Q' k ∈ probSimplex L) ∧
      (∀ k, kl (Q' k) (R k) ≠ ⊤) ∧
      ∀ k P, ENNReal.ofReal (a k) * kl (Q' k) P =
        ENNReal.ofReal (a k) * kl (Q k) P := by
  classical
  refine ⟨fun k => if ENNReal.ofReal (a k) = 0 then R k else Q k, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split
    · exact hR k
    · exact hQ k
  · intro k
    dsimp only
    split
    · simp [kl_diag]
    · rename_i h
      exact fun ht => hfin k (ENNReal.mul_eq_top.mpr (Or.inl ⟨h, ht⟩))
  · intro k P
    by_cases hz : ENNReal.ofReal (a k) = 0 <;> simp [hz]

/-- Retain a strict upper bound on the objective when mixing by a small
positive fraction. -/
private lemma small_fraction {J B y : ℝ≥0∞} (hJ : J < y) (hB : B ≠ ⊤) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ J + ENNReal.ofReal s * B < y := by
  have hc : Continuous fun s : ℝ => J + ENNReal.ofReal s * B :=
    continuous_const.add ((ENNReal.continuous_mul_const hB).comp ENNReal.continuous_ofReal)
  have h₀ : ∀ᶠ s in 𝓝 (0 : ℝ), J + ENNReal.ofReal s * B < y :=
    (hc.tendsto 0).eventually_lt_const (by simpa using hJ)
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  exact (hpos.and (((eventually_lt_nhds zero_lt_one).and h₀).filter_mono
    nhdsWithin_le_nhds)).exists

/-- We do not need realization of the inner infimum. Distribute the positive
multiplier across both infima, then choose a common source. -/
private lemma slack_source {s lam : ℝ} (hs : 0 < s) (ht : s < 1)
    (hlam : 0 < lam) (hc : constraintVal 1 a b W Q U ≤ ENNReal.ofReal lam) :
    ∃ T ∈ probSimplex M,
      ENNReal.ofReal (1 - s) * weightedDiv 1 a b W Q U T T < ENNReal.ofReal lam := by
  have hp := sub_pos.mpr ht
  have h : ENNReal.ofReal (1 - s) * constraintVal 1 a b W Q U < ENNReal.ofReal lam := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc bot_le) ?_
    rw [← ENNReal.ofReal_mul hp.le, ENNReal.ofReal_lt_ofReal_iff hlam]
    exact mul_lt_of_lt_one_left hlam (sub_lt_self _ hs)
  simp only [constraintVal, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, iInf_lt_iff] at h
  obtain ⟨T, hT, hC⟩ := h
  exact ⟨T, hT, hC⟩

/-- A pair of empirical output families with strict slack in both bounds. -/
private lemma strict_pair {lam : ℝ} {y : ℝ≥0∞}
    (hlam : 0 < lam) (hW : ∀ k, IsChannel (W k))
    (h1 : ∀ k z, 0 < outDist P1 (W k) z) (h2 : ∀ k z, 0 < outDist P2 (W k) z)
    (hy : fVI 1 lam P1 P2 W a b < y) :
    ∃ (T : Fin M → ℝ) (Q U : Fin K → Fin L → ℝ), T ∈ probSimplex M ∧
      (∀ k, Q k ∈ probSimplex L) ∧ (∀ k, U k ∈ probSimplex L) ∧
      weightedDiv 1 a b W Q U T T < ENNReal.ofReal lam ∧
      weightedDiv 1 a b W Q U P2 P1 < y := by
  simp only [fVI, iInf_lt_iff] at hy
  obtain ⟨Q, U, hQ, hU, hc, hJ⟩ := hy
  obtain ⟨B, hB, hb⟩ := objective_bound a b h1 h2
  obtain ⟨s, hs, ht, hh⟩ := small_fraction hJ hB
  obtain ⟨T, hT, hC⟩ := slack_source hs ht hlam hc
  let R := fun k => outDist T (W k)
  have hR : ∀ k, R k ∈ probSimplex L := common_output_mem hT hW
  refine ⟨T, fun k => blend s (Q k) (R k), fun k => blend s (U k) (R k), hT,
    fun k => blend_mem hs.le ht.le (hQ k) (hR k),
    fun k => blend_mem hs.le ht.le (hU k) (hR k), ?_, ?_⟩
  · have nonneg : ∀ k z, 0 ≤ outDist T (W k) z := fun k => (hR k).1
    have hz : weightedDiv 1 a b W R R T T = 0 := by simp [weightedDiv, R, kl_diag]
    refine lt_of_le_of_lt (weighted_blend_le hs ht hQ hU hR nonneg nonneg) ?_
    simpa only [hz, mul_zero, add_zero] using hC
  · refine lt_of_le_of_lt (weighted_blend_le hs ht hQ hU hR
      (fun k z => (h1 k z).le) (fun k z => (h2 k z).le)) (lt_of_le_of_lt ?_ hh)
    have hu : ENNReal.ofReal (1 - s) ≤ 1 :=
      (ENNReal.ofReal_le_ofReal (sub_le_self 1 hs.le)).trans_eq ENNReal.ofReal_one
    exact add_le_add (mul_le_of_le_one_left bot_le hu)
      (mul_le_mul_of_nonneg_left (hb R R hR hR) bot_le)

private lemma continuous_weighted
    (hQ : ∀ k, kl (Q k) (outDist P2 (W k)) ≠ ⊤)
    (hU : ∀ k, kl (U k) (outDist P1 (W k)) ≠ ⊤) :
    Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) => weightedDiv 1 p.1 p.2 W Q U P2 P1 := by
  simp only [weightedDiv, one_mul]
  apply continuous_finsetSum
  intro k _
  exact ((ENNReal.continuous_mul_const (hQ k)).comp
    (ENNReal.continuous_ofReal.comp ((continuous_apply k).comp continuous_fst))).add
    ((ENNReal.continuous_mul_const (hU k)).comp
      (ENNReal.continuous_ofReal.comp ((continuous_apply k).comp continuous_snd)))

private lemma true_row_finite {R : Fin L → ℝ} (hR : ∀ z, 0 < R z) (V : Fin L → ℝ) :
    kl V R ≠ ⊤ := by
  simp [kl]
  exact fun z hz => ((hR z).ne' hz).elim

private lemma fVI_upper {lam : ℝ} (hlam : 0 < lam) (hW : ∀ k, IsChannel (W k))
    (h1 : ∀ k z, 0 < outDist P1 (W k) z) (h2 : ∀ k z, 0 < outDist P2 (W k) z) :
    UpperSemicontinuous fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
      fVI 1 lam P1 P2 W p.1 p.2 := by
  rintro ⟨a, b⟩ y hy
  obtain ⟨T, Q, U, hT, hQ, hU, hC, hJ⟩ := strict_pair hlam hW h1 h2 hy
  have hf : weightedDiv 1 a b W Q U T T ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hC.le
  simp only [weightedDiv, one_mul, ENNReal.sum_ne_top, ENNReal.add_ne_top,
    Finset.mem_univ, forall_true_left] at hf
  have hR := common_output_mem hT hW
  obtain ⟨Q', hQ', hq, eqQ⟩ := fill_unused (a := a) hQ hR fun k => (hf k).1
  obtain ⟨U', hU', hu, eqU⟩ := fill_unused (a := b) hU hR fun k => (hf k).2
  have same (P P' : Fin M → ℝ) : weightedDiv 1 a b W Q' U' P P' =
      weightedDiv 1 a b W Q U P P' := by
    simp only [weightedDiv, one_mul, eqQ, eqU]
  rw [← same] at hC hJ
  have hc := continuous_weighted (W := W) (P2 := T) (P1 := T) (Q := Q') (U := U') hq hu
  have hj := continuous_weighted (W := W) (P2 := P2) (P1 := P1) (Q := Q') (U := U')
    (fun k => true_row_finite (h2 k) _) (fun k => true_row_finite (h1 k) _)
  filter_upwards [(hc.tendsto (a, b)).eventually_lt_const hC,
    (hj.tendsto (a, b)).eventually_lt_const hJ] with p cp jp
  have ok : constraintVal 1 p.1 p.2 W Q' U' ≤ ENNReal.ofReal lam :=
    iInf_le_of_le T (iInf_le_of_le hT cp.le)
  exact lt_of_le_of_lt (iInf_le_of_le Q' (iInf_le_of_le U'
    (iInf_le_of_le hQ' (iInf_le_of_le hU' (iInf_le_of_le ok le_rfl))))) jp

private lemma compact_allocations : IsCompact (probSimplex K) := by
  have hclosed : IsClosed (probSimplex K) := by
    have h : probSimplex K = (⋂ k, {x : Fin K → ℝ | 0 ≤ x k}) ∩
        {x : Fin K → ℝ | ∑ k, x k = 1} := by
      ext x
      simp [probSimplex]
    rw [h]
    exact (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const)
  refine (isCompact_Icc (a := (0 : Fin K → ℝ)) (b := 1)).of_isClosed_subset
    hclosed (fun x hx => ⟨hx.1, fun k => ?_⟩)
  exact (Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ k)).trans_eq hx.2

/-- For two channels with positive true output laws, the variational
exponent attains a maximum on the full allocation square. -/
theorem fVI_attains {P1 P2 : Fin 4 → ℝ} {W : Fin 2 → Fin 4 → Fin 3 → ℝ}
    (hW : ∀ k, IsChannel (W k))
    (h1 : ∀ k z, 0 < outDist P1 (W k) z) (h2 : ∀ k z, 0 < outDist P2 (W k) z) :
    ∃ a b : Fin 2 → ℝ, a ∈ probSimplex 2 ∧ b ∈ probSimplex 2 ∧
      ∀ c d, c ∈ probSimplex 2 → d ∈ probSimplex 2 →
        fVI 1 (1/100) P1 P2 W c d ≤ fVI 1 (1/100) P1 P2 W a b := by
  have he : (probSimplex 2).Nonempty :=
    ⟨fun _ => 1/2, fun _ => by norm_num, by norm_num⟩
  have usc := fVI_upper (lam := 1/100) (by norm_num) hW h1 h2
  obtain ⟨⟨a, b⟩, hab, hm⟩ := (usc.upperSemicontinuousOn _).exists_isMaxOn (he.prod he)
    (compact_allocations.prod compact_allocations)
  exact ⟨a, b, hab.1, hab.2, fun c d hc hd => isMaxOn_iff.mp hm (c, d) ⟨hc, hd⟩⟩

end Arxiv1903_05819
