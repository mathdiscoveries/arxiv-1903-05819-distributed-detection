# When Both Sequences Must Split in Distributed Detection

For the simplified exponent of He, Zhou and Tan, two deterministic maps force *every* maximizing pair to use both channels for both the test sequence and the first training sequence. The second training sequence uses the first map throughout. A separate instance has strictly positive stochastic local channels.

## Compared theorems

All 11 of 11 declarations in [comparator.json](comparator.json) have pure-kernel proofs. [Challenge.lean](Challenge.lean) gives the specifications with intentional placeholders. [Solution.lean](Solution.lean) imports the proved library. The solution and its dependencies use no placeholders or native evaluation.

- C1 and C2 refute existence of a deterministic maximizing pair by the strictly positive example. The split on the first training sequence gives at least 8 and all four corners give at most 2.
- C3 through C8 give the four-letter data and the estimates for every positive ε at most 1/1000. Each omitted row leaves one input whose point mass has low cost on every active row.
- C9 proves attainment. C10 excludes every boundary point. C11 proves that the advantage of the equal split over the boundary grows without bound as ε tends to zero.

The label `Arxiv1903_05819.conjecture_5` in the docstrings of `not_conjecture_5` in [Challenge.lean](Challenge.lean) and [Disproof.lean](DistributedDetectionDisproof/Disproof.lean) is the original problem identifier. It names Conjecture 5 of He, Zhou and Tan (`arXiv:1903.05819v3`, Sec. II-E1) as declared in the target problem statement `target.lean` (SHA-256 `f212ac64b65e2c7a147f7c3c55964b38317a6290127dd6016d0f61cb6f63eac3`). This package does not declare or assume it. The proposition of Conjecture 5 is written out inline under the negation in `not_conjecture_5`, so no statement here depends on that declaration.

The [axiom audit](DistributedDetectionDisproof/Verify.lean) covers 25 declarations using only the standard axioms. [Sanity.lean](DistributedDetectionDisproof/Sanity.lean) checks 28 examples and counterexamples across 14 definitions. The numerical grid in the paper illustrates the separate stochastic example and provides no proof of optimality.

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
