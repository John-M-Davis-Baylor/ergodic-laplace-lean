# An Ergodic Approach to Laplace Transforms on Time Scales in Lean 4

Lean 4 (`v4.36.0`) formalization of **Billy J. Jackson and John M. Davis**, *An ergodic approach to Laplace transforms on time scales*, *Journal of Mathematical Analysis and Applications* **502** (2021), 125231 ([doi:10.1016/j.jmaa.2021.125231](https://doi.org/10.1016/j.jmaa.2021.125231)), built on [`ergodic-psw-lean`](https://github.com/John-M-Davis-Baylor/ergodic-psw-lean), [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales) and Mathlib.

- **Summary of corrections:** [`notes/corrections.md`](notes/corrections.md)
- **Blueprint source:** [`blueprint/src/content.tex`](blueprint/src/content.tex)
- **Published paper:** https://doi.org/10.1016/j.jmaa.2021.125231 (the article itself is not reproduced here)
- **Licenses:** Code Apache-2.0 (`LICENSE`); Blueprint exposition CC-BY-4.0 (`blueprint/LICENSE`).

The paper computes the region of convergence of the Laplace transform on a time scale from the asymptotic extended graininesses and their relative frequencies, and inverts the transform by a Bromwich integral over the boundary of this region. Some printed statements fail. For those, Lean proves a corrected statement. The two main changes are:

- For irregular time scales the region is the *intersection* of the regions of the ergodic components, not their union (`section_3_blocks`).
- Lemma 5.1 and Theorem 5.2 need a stronger decay of $F$ if the time scale has both jumps and intervals. Without it, $F(z)=1/z^2$ on $\{0,1\}\cup[2,3]\cup\{4\}\cup[5,6]\cup\cdots$ is a counterexample (`theorem_5_2_counterexample`). For $\mathbb P_{a,b}$ and for discrete regular time scales no stronger decay is needed.

## Traceability

Names are in the namespace `ErgodicLaplace` unless a longer name is given.

| Paper | Lean declarations | Module |
| --- | --- | --- |
| Theorem 1.1 and Definitions 1.1–1.5 | in [`ergodic-psw-lean`](https://github.com/John-M-Davis-Baylor/ergodic-psw-lean#traceability) (`PSW.isExpStable_scalar_iff`, `Decomposition`, `asymptotic`, `RegularData`) | dependency |
| Equation (1.1), absolute convergence | `BPCh3.HasLaplace`, `ConvergesAbs`, `ROC`, `ExpOrder` | `Convergence` |
| Equation (2.1) | `gap`, `convergesAbs_of_gap`, `mem_ROC_of_gap`; sharpness: `not_hasLaplace_of_gap`, `gap_le_of_mem_ROC` | `Convergence` |
| (2.1) as a sum over the extended graininesses | `integral_gap_eq_sum`, `gap_iff_sum`, `gap_iff_functional` | `Averages` |
| Equation (2.2) | not equivalent to (2.1): `equation_2_2_false` | `Averages` |
| Lemma 3.1 | `ErgodicPSW.lemma_2_1`, `ErgodicPSW.liminf_eq_iInter` | dependency |
| Section 3, the ergodic decomposition, (3.1) and (3.2) | intersection instead of union: `section_3_iInter`, `section_3_blocks`, `section_3_regular`, `convRegion_subset_ROC`, `growth_le_of_mem_ROC` | `Region` |
| Section 3.1, $\mathbb P_{a_k,b_k}$ and $h(m_k)\mathbb Z$ | `periodic_region`, `section_3_1_representative` | `Periodic` |
| Equations (3.3) and (3.4), Morse theory | `morse`, `equation_3_4`, `equation_3_3_morse`, `component_isPreconnected`, `component_holes` | `Morse`, `Holes` |
| Example 3.1 | `example_3_1_region`, `example_3_1_saddle`, `example_3_1_level`, `example_3_1_solutions`, `example_3_1_components`, `example_3_1_numbers` | `Example31` |
| Example 3.2, Figure 6 (values of $c$) | `example_3_2_region₁`, `example_3_2_region₂`, `example_3_2_disconnects₁`, `example_3_2_disconnects₂`, `example_3_2_R`, `figure_6` | `Example32`, `LambertW` |
| Example 3.3 | `example_3_3_T3_iInter`, `example_3_3_T3`, `example_3_3_T4_iInter`, `example_3_3_T4`, `example_3_3_T4_proper` | `Example33` |
| End of Section 3, conservative estimates | `halfPlane_subset_component`, `hilger_subset_component` | `Monotone` |
| Section 4, (4.1)–(4.3) | `convergesAbs_neg`, `not_convergesAbs_neg`, `section_4_iInter`, `section_4_blocks`, `section_4_regular`, `section_4_bilateral`, `section_4_symmetric` | `Bilateral` |
| Example 4.1 | `example_4_1_carrier`, `example_4_1_pos`, `example_4_1_neg`, `example_4_1_overlap`, `example_4_1_strip`, `example_4_1_converges` | `Example41` |
| Lemma 5.1 | corrected: `lemma_5_1_periodic`, `lemma_5_1_regular`; false as printed: `lemma_5_1_counterexample` | `Lemma51`, `Counterexample` |
| Theorem 5.2, (5.2) and (5.3) | corrected: `theorem_5_2_periodic`, `theorem_5_2_regular`, `theorem_5_2_discrete`; false as printed: `theorem_5_2_counterexample`; the steps: `cauchy_curve`, `inversion_core` | `InversionTheorem`, `Counterexample`, `Contour`, `Green`, `Cauchy`, `CauchyFormula`, `Inversion` |
| Example 5.1, poles and residues | `cosh_sqrt_eq_zero_iff`, `residue_zero`, `residue_pole` | `Residues51` |
| Example 5.1, the series | `hasSum_F51`, `example_5_1_summable`, `example_5_1_series`, `example_5_1_terms`, `example_5_1_diverges` | `PartialFraction`, `Series51`, `Example51Series` |
| Example 5.1, decay on $\mathbb P_{a,b}$ | `example_5_1_decay`, `example_5_1_blowup`, `example_5_1_trivial`, `example_5_1_roots`, `example_5_1_P_2_60`, `example_5_1_P_2_3` | `Example51` |

Not formalized: the figures (apart from the values of $c$ for Figure 6), the interpretation in terms of ergodic theory and probability in Section 3, and Theorem 5.2 for $\mathbb T=\mathbb R$, which is classical.

## Build & Verification

```bash
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
```

`ErgodicLaplace.lean` imports every module. All declarations compile with **0 `sorry`s** and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Citation

```bibtex
@article{jackson2021ergodic,
  author  = {Jackson, Billy J. and Davis, John M.},
  title   = {An ergodic approach to {L}aplace transforms on time scales},
  journal = {Journal of Mathematical Analysis and Applications},
  year    = {2021},
  volume  = {502},
  pages   = {125231},
  doi     = {10.1016/j.jmaa.2021.125231}
}
```
