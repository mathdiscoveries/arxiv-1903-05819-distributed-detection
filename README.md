# `DistributedDetectionDisproof` (Lean 4 Formalization)

Pure-kernel Lean `v4.35.0` + Mathlib `v4.35.0` formalization refuting Conjecture 5 of Haiyun He, Lin Zhou, and Vincent Y. F. Tan (*Distributed Detection with Empirically Observed Statistics*, `arXiv:1903.05819v3`, Sec. II-E1; IEEE TIT 66(7), 2020, p. 4354, statement parity verified verbatim).

## Compared Theorems (2 of 2)

Both compared declarations listed in `comparator.json` are proved unconditionally in `Solution.lean` and `DistributedDetectionDisproof/Disproof.lean` with zero `sorry` in `Solution.lean` and the proved library, zero `native_decide`, zero external Lean barriers, and standard Lean axioms `{propext, Classical.choice, Quot.sound}` only (after submission, Palomar Comparator verifies `Solution.lean` against `Challenge.lean`, which intentionally holds `sorry` placeholders):

1. `Arxiv1903_05819.not_conjecture_5_strictly_positive` — existential refutation proving there exists a strictly positive interior counterexample (`V ∈ 𝒱_I`, `α, λ > 0`, all entries of `P1, P2, W_k` strictly positive) on which no deterministic pair maximizes `fVI`; proved inside `Disproof.lean` via the explicit witness at `K = 2`, `M = L = 3`, `V = I_3`, `α = 1`, `λ = 1/64`, `ε = exp(-260)` where all four deterministic pairs satisfy `fVI ≤ 2` while `a' = (1, 0)`, `b' = (1/2, 1/2)` satisfies `fVI ≥ 8`.
2. `Arxiv1903_05819.not_conjecture_5` — negation of the same existence statement on the larger domain of arbitrary channels `W_k` and `α, λ ≥ 0` (derived directly from `not_conjecture_5_strictly_positive`).

Conjecture 5 says that the maximizing vectors are deterministic for all `α, λ ∈ ℝ_+`. Both theorems refute the claim that every instance has a deterministic maximizing pair `(a, b)`. The first takes `ℝ_+` as `α, λ > 0`, the second as `α, λ ≥ 0`.

## Package Layout

- `Challenge.lean` — standalone statement-first Palomar specification (all 9 pure term-mode definitions for Eqn. (25) and Conjecture 5 of He, Zhou, and Tan, `arXiv:1903.05819v3`, plus both compared theorem signatures with intentional Palomar Comparator `sorry` placeholders).
- `Solution.lean` — Palomar Comparator solution module re-exporting `DistributedDetectionDisproof`.
- `DistributedDetectionDisproof.lean` — root library barrel (`Defs` + `Disproof`).
- `DistributedDetectionDisproof/Defs.lean` — 9 pure term-mode specification definitions (`probSimplex`, `IsDeterministic`, `IsChannel`, `InVI`, `outDist`, `kl`, `weightedDiv`, `constraintVal`, `fVI`), identical to `Challenge.lean`.
- `DistributedDetectionDisproof/Disproof.lean` — complete pure-kernel strictly positive counterexample proof refuting Conjecture 5 (`arXiv:1903.05819v3`, Sec. II-E1) with explicit minimal Mathlib imports.
- `DistributedDetectionDisproof/Verify.lean` — `#print axioms` audit covering all 2 public proved theorems.
- `DistributedDetectionDisproof/Sanity.lean` — 18 affirmative and negative definition calibration tests exercising all 9 specification definitions.
- `DistributedDetectionDisproof/BARRIERS.md` — external Lean barrier log (`0` barriers).
- Companion write-up and archive: <https://mathdiscoveries.org/results/arxiv-1903-05819-distributed-detection>.

## Build & Verification

```bash
lake build
lake env lean DistributedDetectionDisproof/Verify.lean
lake env lean DistributedDetectionDisproof/Sanity.lean
```

## Prior Work and Antecedents

- H. He, L. Zhou, and V. Y. F. Tan, *Distributed Detection with Empirically Observed Statistics*, `arXiv:1903.05819` (`arXiv:1903.05819v3`, 10 Feb 2020, read in full; published in *IEEE Trans. Inform. Theory* 66(7), 2020, 4349–4367, `doi:10.1109/tit.2020.2973093`, `Zbl 1446.94034`; Conjecture 5 on p. 4354 and Eqn. (25) verified verbatim against `arXiv:1903.05819v3`): source of Eqn. (25) and Conjecture 5 (Sec. II-E1).
- J. N. Tsitsiklis, *Decentralized detection by a large number of sensors*, *Math. Control Signals Systems* 1(2) (1988), 167–182, `doi:10.1007/BF02551407` (Crossref metadata verified; known-distribution antecedent summarized in `arXiv:1903.05819v3`).
- M. Gutman, *Asymptotically optimal classification for multiple tests with empirically observed statistics*, *IEEE Trans. Inform. Theory* 35(2) (1989), 401–408, `doi:10.1109/18.32134` (Crossref metadata verified; empirical classification antecedent summarized in `arXiv:1903.05819v3`).
- L. Bai, J. Diao, and L. Zhou, *Achievable Error Exponents for Almost Fixed-Length Binary Classification*, IEEE ISIT 2022, `doi:10.1109/isit50566.2022.9834418` (full text read, 6 pp.; cites He, Zhou, and Tan (2020) without addressing Conjecture 5).
- J. Diao, L. Zhou, and L. Bai, *Achievable Error Exponents for Almost Fixed-Length M-ary Classification*, IEEE ISIT 2023, `doi:10.1109/isit54713.2023.10206654` (full text read, 6 pp.; cites He, Zhou, and Tan (2020) without addressing Conjecture 5).
- Related forward-citing literature reviewed during prior-work screening (none resolve Conjecture 5): Haghifam, Tan, and Khisti (*Sequential Classification With Empirically Observed Statistics*, *IEEE Trans. Inform. Theory* 67(5), 2021, 3095–3113, `doi:10.1109/tit.2021.3059272`, `arXiv:1912.01170`); He, Zhang, and Tan (*Optimal Change-Point Detection With Training Sequences in the Large and Moderate Deviations Regimes*, *IEEE Trans. Inform. Theory* 67(10), 2021, 6758–6784, `doi:10.1109/tit.2021.3092753`, `arXiv:2003.06511`); and Zhou, Wei, Hero, and collaborators on outlier hypothesis testing (*IEEE Trans. Inform. Theory* 68(6), 2022, 3585–3607, `doi:10.1109/tit.2022.3151719`, `arXiv:2009.03505`) and statistical sequence matching (`arXiv:2201.09200`, `arXiv:2407.02816`, `arXiv:2506.03976`, `arXiv:2608.10455`).

No prior refutation or resolution of Conjecture 5 was found in the searches logged. Haiyun He's 2022 NUS Ph.D. thesis was available only in a 24-page ProQuest preview and its full text was not obtained or read.

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
