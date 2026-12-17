# DualityConcavityMultipleAggregators (Lean 4)

> Generated and machine-checked by AI systems. No human mathematician has yet refereed the proof.

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of Yield-Multiple Duality Distortion, the L-estimator / Ordered Weighted Average (OWA) parity dichotomy, coherent-OWA minimax duality, even-dimension Geometric-CVaR, the universal concave duality-breakdown trade-off and its simultaneous attainment across all admissible dimensions by the Balanced-Score Deviation Mean `B_n`, half-sample breakdown impossibility, Marcus-Lopes parallel-sum concavity (Classical Background Lemma 13), central elementary symmetric quotients `Q_n^*` with exact survival gaps to `B_n`, real-analytic zero-earnings continuation and simultaneous-zero positive slopes on the nonnegative face vs. positive-filtered valuation cliffs, and two companion variadic merge-invariance propositions.

Companion write-up and archive: <https://mathdiscoveries.org/results/duality-concavity-multiple-aggregators>.

## Compared Declarations (8 Core Theorems + 1 Classical Background Lemma + 2 Companion Propositions = 11 of 11 Exact)

All 11 declarations listed in `comparator.json` are specified in `Challenge.lean` and proved unconditionally in pure-kernel Lean 4 (`DualityConcavityMultipleAggregators`, re-exported by `Solution.lean`):

1. `DualityConcavityMultipleAggregators.lEstimator_even_duality_infinite` *(Theorem 7)*
2. `DualityConcavityMultipleAggregators.lEstimator_odd_support_and_median_uniqueness` *(Theorem 8)*
3. `DualityConcavityMultipleAggregators.coherent_owa_concavity_and_minimax_duality` *(Theorem 9)*
4. `DualityConcavityMultipleAggregators.geomCVaR_even_wall_breaker` *(Theorem 10)*
5. `DualityConcavityMultipleAggregators.concave_duality_breakdown_tradeoff_and_balanced_mean` *(Theorem 11)*
6. `DualityConcavityMultipleAggregators.half_sample_breakdown_impossibility` *(Theorem 12)*
7. `DualityConcavityMultipleAggregators.parallelSum_recurrence_and_marcusLopes_superadditivity` *(Classical Background Lemma 13)*
8. `DualityConcavityMultipleAggregators.centralElemSymQuotient_properties_and_gap` *(Theorem 14)*
9. `DualityConcavityMultipleAggregators.zeroEarnings_cliffs_and_centralQuotient_smooth_extension` *(Theorem 15)*
10. `DualityConcavityMultipleAggregators.variadic_pair_merge_envelope_and_breakdown` *(Companion Proposition 16)*
11. `DualityConcavityMultipleAggregators.mm_tau_enterprise_multiple_uniqueness_and_gap` *(Companion Proposition 17)*

## Verification Surface

- `Challenge.lean`: Frozen specification containing all 46 project-local definitions (45 reachable from the 11 theorem statements plus `recipMultipleAgg`) and all 11 compared declarations.
- `Solution.lean`: Re-exports `DualityConcavityMultipleAggregators` without introducing additional axioms or `sorry`.
- `comparator.json`: Lists all 11 compared declarations under permitted axioms `propext`, `Classical.choice`, and `Quot.sound` (`0 sorry` outside `Challenge.lean`, `0 native_decide`).
- `DualityConcavityMultipleAggregators/Sanity.lean`: 107 named theorems: 46 affirmative and 46 negative definition checks across all 46 specification definitions, 11 concrete theorem-application checks (one per compared declaration), and 4 hypothesis-satisfiability witnesses covering all 4 binder-bearing compared declarations (the remaining 7 are closed propositions).
- `DualityConcavityMultipleAggregators/Verify.lean` and `DualityConcavityMultipleAggregators/axioms.out`: `#print axioms` reports for 133 explicitly listed public theorems and lemmas (11 compared + 122 supporting lemmas, excluding the 107 `Sanity.lean` declarations).
- `DualityConcavityMultipleAggregators/receipt.json` and `DualityConcavityMultipleAggregators/fidelity.json`: Kernel verification receipt and automated blind statement-fidelity assessment (`11 of 11` declarations exact, `0` blocking findings, `46 of 46` domain-model checks exact, `50 of 50` merged static/kernel footguns verified safe).

## Build and Comparator Replay

```sh
lake build DualityConcavityMultipleAggregators Challenge Solution DualityConcavityMultipleAggregators.Sanity
lake env lean DualityConcavityMultipleAggregators/Verify.lean
```

To verify `Challenge.lean` against `Solution.lean` via `comparator.json`, run the Lean `comparator` tool on `comparator.json` after building `Challenge` and `Solution`.

## Prior Work

Key classical and related works credited in `formalization.yaml` and logged in the literature search:

- M. Marcus and L. Lopes, *Inequalities for Symmetric Functions and Hermitian Matrices*, Canadian Journal of Mathematics 9 (1957), 305-312, `doi:10.4153/CJM-1957-037-9` (classical superadditivity and concavity of consecutive elementary symmetric quotients `e_k / e_{k-1}`, formalized in Classical Background Lemma 13 and applied to `Q_{2r+1}^*`).
- J. B. McLeod, *On four Inequalities in Symmetric Functions*, Proceedings of the Edinburgh Mathematical Society 11 (1959), 211-219, `doi:10.1017/S0013091500021921`, and P. Bullen and M. Marcus, *Symmetric means and matrix inequalities*, Proceedings of the American Mathematical Society 12 (1961), 285-290, `doi:10.1090/S0002-9939-1961-0121374-0` (classical concavity of general elementary symmetric quotients `(e_k / e_{k-l})^{1/l}`, covering `Q_{2r}^* = sqrt(e_{r+1}/e_{r-1})`).
- W. N. Anderson Jr., T. D. Morley, and G. E. Trapp, *Symmetric function means of positive operators*, Linear Algebra and its Applications 60 (1984), 129-143, `doi:10.1016/0024-3795(84)90075-2` (`Zbl 0575.47001`; classical operator source originating the parallel-sum recurrence formalized in scalar form in Classical Background Lemma 13), T. Ando, *An inequality between symmetric function means of positive operators* (1983), `Zbl 0532.47015` (`https://zbmath.org/3844434`; displays the recursion while crediting Anderson, Morley, and Trapp), and G. E. Trapp, *Hermitian semidefinite matrix means and related matrix inequalities: an introduction*, Linear and Multilinear Algebra 16 (1984), 113-123, `doi:10.1080/03081088408817613` (introductory survey).
- S. Sra, *New concavity and convexity results for symmetric polynomials and their ratios* (2018; Linear and Multilinear Algebra 2020, `Zbl 1459.26027`), `arXiv:1803.10141` (inductive concavity proof via parallel-sum recursion for symmetric polynomial ratios and power generalizations).
- C. Acerbi, *Spectral measures of risk: A coherent representation of subjective risk aversion*, Journal of Banking & Finance 26(7) (2002), 1505-1518, `doi:10.1016/S0378-4266(02)00281-9` (spectral-risk coherence matching Part 1 of Theorem 9).
- W. E. Diewert, *Axiomatic and Economic Approaches to Elementary Price Indexes*, NBER Working Paper 5104 (1995), `doi:10.3386/w5104` (index-number time-reversal duality context).
- P. L. Davies and U. Gather, *Breakdown and groups*, The Annals of Statistics 33(3) (2005), 977-1035 (with discussion and rejoinder), `doi:10.1214/009053604000001138` (group-equivariant finite-sample breakdown bounds contextualizing the logarithmic-coordinate half-sample wall of Theorem 12).
- X. He, X. Pan, K. M. Tan, and W.-X. Zhou, *Smoothed quantile regression with large-scale inference*, Journal of Econometrics 232(2) (2023), 367-388, `doi:10.1016/j.jeconom.2021.07.010`, `arXiv:2012.05187` (general convolution-smoothed quantile regression framework whose intercept-only median with unit-bandwidth Laplace kernel yields the same score `sgn(x)(1 - exp(-|x|))` on log yields as `log B_n`).
- F. Modigliani and M. H. Miller, *Corporate Income Taxes and the Cost of Capital: A Correction*, American Economic Review 53(3) (1963), 433-443, `https://www.jstor.org/stable/1809167`, M. H. Miller, *The Modigliani-Miller Propositions After Thirty Years*, Journal of Economic Perspectives 2(4) (1988), 99-120, `doi:10.1257/jep.2.4.99`, and P. Fernández, *The Value of Tax Shields with a Fixed Book-Value Leverage Ratio* (2005), `doi:10.2139/ssrn.827345` (perpetual-debt tax-shield benchmark and debt-policy scope for Companion Proposition 17).
- Z. Daróczy, *A general inequality for means*, Aequationes Mathematicae 7(1) (1971), 16-21, `doi:10.1007/BF01818688` (original zero-sum definition of deviation means), Zs. Páles, *On homogeneous quasideviation means*, Aequationes Mathematicae 36(2-3) (1988), 132-152, `doi:10.1007/BF01836086` (ordinary positively homogeneous representation `E(x, t) = g(t) f(x/t)`), Z. Páles and P. Pasteczka, *On the best Hardy constant for quasi-arithmetic means and homogeneous deviation means*, Mathematical Inequalities & Applications 21(2) (2018), 585-599, `doi:10.7153/mia-2018-21-43`, `arXiv:1710.02060` (Section 2.2, Theorem 2.3 on positive-domain homogeneous deviation means situating `B_n` in Theorem 11 Part 2), and Z. Daróczy and Zs. Páles, *Generalized-homogeneous deviation means*, Publicationes Mathematicae Debrecen 33(1-2) (1986), 53-65, `Zbl 0607.39003` (`https://zbmath.org/3981716`; related stronger generalized-homogeneous product-array notion).
- J. Liu, D. Nissim, and J. Thomas, *Equity Valuation Using Multiples*, Journal of Accounting Research 40(1) (2002), 135-172, `doi:10.1111/1475-679X.00042`, and *Is Cash Flow King in Valuations?*, Financial Analysts Journal 63(2) (2007), 56-68, `doi:10.2469/faj.v63.n2.4522`; V. Herrmann and F. Richter, *Pricing with Performance-Controlled Multiples*, Schmalenbach Business Review 55(3) (2003), 194-219, `doi:10.1007/BF03396674`; I. Dittmann and E. G. Maug, *Biases and Error Measures: How to Compare Valuation Methods* (2006), `doi:10.2139/ssrn.947436`; R. W. Holthausen and M. E. Zmijewski, *Valuation with Market Multiples*, Journal of Applied Corporate Finance 24(3) (2012), 26-38, `doi:10.1111/j.1745-6622.2012.00387.x`; and G. E. Matthews, *When Averaging Multiples, the Arithmetic Mean Is Inferior to the Harmonic Mean*, Business Valuation Review 40(2) (2021), 61-67, `doi:10.5791/21-00002`.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
