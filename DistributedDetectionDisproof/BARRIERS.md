# Formalization Coverage and Scope Boundaries (`DistributedDetectionDisproof`)

## Coverage Summary

Both compared theorems refuting Conjecture 5 of He, Zhou, and Tan (`arXiv:1903.05819v3`, Sec. II-E1, optimal type-II exponent Eqn. (25)) are formalized unconditionally in pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) with zero `sorry` outside `Challenge.lean`, zero `native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only:
- `Arxiv1903_05819.not_conjecture_5_strictly_positive`: existential refutation showing a strictly positive interior counterexample exists (`V ∈ 𝒱_I`, `α, λ > 0`, all entries of `P1, P2, W_k` strictly positive; proved in `Disproof.lean` via an explicit witness at `K = 2`, `M = L = 3`, `V = I_3`, `α = 1`, `λ = 1/64`, `ε = exp(-260)`).
- `Arxiv1903_05819.not_conjecture_5`: negation of the universal existence statement of Conjecture 5 (at least one deterministic pair is a maximizer) for arbitrary channels `W_k` and `α, λ ≥ 0`.

## Explicit Scope Notes

1. **Deterministic-channel restriction outside scope:** The counterexample uses strictly positive stochastic channels `W_0`, `W_1` (explicitly permitted by Conjecture 5 in Sec. II-E1 of `arXiv:1903.05819v3`). Whether Conjecture 5 fails when every channel `W_k` is restricted to a deterministic (`0`/`1`) compressor matrix is not settled by this witness and lies outside the scope of this formalization.
2. **Prior-work search scope:** No prior refutation of Conjecture 5 was found in the searches logged. The IEEE TIT 2020 statement of Conjecture 5 (p. 4354) and Eqn. (25) was verified verbatim against `arXiv:1903.05819v3`, and five forward-citing papers (IEEE TIT 2021 sequential classification and change-point detection, IEEE TIT 2022 outlier hypothesis testing, and IEEE ISIT 2022 and ISIT 2023) were read in full. Haiyun He's 2022 NUS Ph.D. thesis was available only in a 24-page ProQuest preview (where p. 5 repeats the conjecture "under certain conditions"); its full text (Chapters 2 and 5) was not obtained or read.
