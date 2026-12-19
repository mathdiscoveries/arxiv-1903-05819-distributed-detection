# `DistributedDetectionDisproof` Module Overview

- `Defs.lean` — all 9 pure term-mode specification definitions (`probSimplex`, `IsDeterministic`, `IsChannel`, `InVI`, `outDist`, `kl`, `weightedDiv`, `constraintVal`, `fVI`) matching `Challenge.lean` verbatim (Eqn. (25) of `arXiv:1903.05819v3`).
- `Disproof.lean` — strictly positive interior counterexample at `K = 2`, `M = L = 3`, `α = 1`, `λ = 1/64`, `V = I_3`, `ε = exp(-260)`, proving `not_conjecture_5_strictly_positive` and `not_conjecture_5`.
- `Verify.lean` — axiom audit printing `#print axioms` for both public proved theorems.
- `Sanity.lean` — 18 affirmative and negative definition calibration tests covering all 9 specification definitions.
- `BARRIERS.md` — records zero external Lean barriers.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
