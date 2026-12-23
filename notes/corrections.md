# Corrections found by the formalization

This note lists, in our own words, what changes in Jackson and Davis, *An ergodic approach to Laplace transforms on time scales*, J. Math. Anal. Appl. 502 (2021), 125231, [doi:10.1016/j.jmaa.2021.125231](https://doi.org/10.1016/j.jmaa.2021.125231). Read it next to the published article.

Lean names are in the namespace `ErgodicLaplace`. The Lean theorems prove the corrected statements. An entry without a Lean name was checked by hand only.

## Statements

| Place | Correction | Reason | Lean |
| --- | --- | --- | --- |
| Section 3, end of the ergodic decomposition; Section 3.1 | The region is the **intersection** of the regions (3.2) of the ergodic components, not their union. The same holds for $ROC(E_m[\mathbb T])$ and $S_{\mathbb C}(E_m[\mathbb T])$. | (2.1) needs a negative upper limit, so (3.1) must hold for *all* large $n$. The region is the lower limit of the sets $E_n(z)$. This is the same change as in Theorem 3.1 of the companion paper. | `section_3_iInter`, `section_3_blocks`, `section_3_1_representative` |
| Section 3, zero frequencies | Every asymptotic graininess of a jump keeps a positive frequency in every limiting vector. | Otherwise (3.2) does not decide the point $z=-1/m$. | `section_3_iInter`, `not_mem_convRegion_of_zero` |
| (2.1), sharpness | (2.1) is sufficient on every time scale, also with unbounded graininess. It is necessary up to the boundary: if the upper limit is positive, the transform of $e_c(t,0)$ diverges. The case of upper limit $0$ stays open. | The estimate in Section 2 gives one direction only. | `mem_ROC_of_gap`, `not_hasLaplace_of_gap`, `gap_le_of_mem_ROC` |
| (2.2) | (2.2) is weaker than (2.1), not equivalent to it. | On $\{0,2,3,4,\dots\}$ with $z=-(c+2)$ the products are finally constant and less than $1$, but the averages in (2.1) tend to $0$. The arguments must use the averages. | `equation_2_2_false` |
| (3.4) | Remove the factor $2$: $m^*+\sum_i m_id_i/(1+m_ix)=0$. | The factor belongs to $f^2$, where $m^*$ has it too. | `equation_3_4` |
| Section 3.2, "multiply connected" | What disconnects is the complement and the boundary of the ROC. The solution set of (3.2) itself is always connected. The number of components of the complement is one more than the number of saddles above the critical level. | Along vertical lines $f$ decreases in $\lvert y\rvert$. | `component_isPreconnected`, `component_holes` |
| Example 3.1, saddle | $x=-(\alpha+\delta)/(2\alpha\delta)$; the $2$ is missing. | Solve the second equation of the system. The level surface and the printed numbers belong to the corrected value. | `example_3_1_saddle`, `example_3_1_level`, `example_3_1_numbers` |
| Example 3.1 and the caption of Figure 4 | There are two values of $\delta$ for $\alpha$ sufficiently **small**, namely $\alpha c<(\sqrt2-1)/2$. | $\delta_2>0$ exactly in this case. | `example_3_1_solutions`, `example_3_1_components` |
| Example 3.2 | For $c\ge0$ the conditions are correct, for the complement of the region, and they are also necessary. The two real boundary points to the left of $-1/b$ are $-(R_1+2/b)$ and $-(R_2+2/b)$. The argument of $W_0$ and $W_{-1}$ must be strictly larger than $-1/e$. | The Lambert function gives the solutions of $f(x,0)=1$ after the shift by $2/b$. At $-1/e$ the two components touch. | `example_3_2_disconnects₁`, `example_3_2_disconnects₂`, `example_3_2_R` |
| Example 3.3, $\mathbb T_3$ | The ROC is $\overline{\mathrm{Re}}^{\,5}_m(z)>2$, as printed. The reason is that this is the *smallest* of the three regions. | The union would be the region of the component of $m_1=1$. | `example_3_3_T3` |
| Example 3.3, $\mathbb T_4$, vector | $\vec p_2=(57,50,38)/145$ in the order $.3,1,21$; printed $(57,49,39)/145$. | After $145\cdot10^{n-1}$ terms the counts are in the ratio $57:50:38$. | `blocks4`, `example_3_3_T4_iInter` |
| Example 3.3, $\mathbb T_4$, region | The ROC is the region of the component of the *smallest* graininess $.3$. It is a proper subset of the other two. | It is the intersection of the three. | `example_3_3_T4`, `example_3_3_T4_proper` |
| Example 3.3, last remark | $I_{z_{\max}}$ is a superset of the ROC of $\mathbb T_4$, so it is not a safe estimate. The exterior $\mathrm{Re}_{\mu_{\min}}(z)>c$ of the disk and the half plane $\mathrm{Re}(z)>c$ are safe. | An intersection is contained in each of its members. | `example_3_3_T4_proper`, `hilger_subset_component`, `halfPlane_subset_component` |
| Section 4, $R^-$ | $R^-$ is the intersection of the solution sets of (4.3), without the points $z=-1/m$ for graininesses $m$ of $\mathbb T^-$. | At such a point the left side of (4.3) is infinite, but $z$ is not regressive. | `section_4_blocks`, `section_4_regular` |
| Section 4, convergence over $\mathbb T^-$ | Assume that the graininess of $\mathbb T^-$ is bounded. | The proof compares $e_{\ominus z}$ at $\sigma(t)$ and $t$. | `convergesAbs_neg`, `section_4_bilateral` |
| Example 4.1 | For $c^+=c^-=5$ the overlap is nonempty, as printed, but it contains no nonnegative real number. For $c^-=6$ it does. | Computed at rational points. | `example_4_1_overlap`, `example_4_1_strip` |
| Lemma 5.1 | $e_z(t,0)$ need not be bounded in $z$ on the curve. For a periodic time scale $\lvert e_z(t,0)\rvert\le C(1+\lvert z\rvert)^J\lvert e_c(t,0)\rvert$, where $J$ is the number of jumps in a period without its last maximal interval. For $\mathbb P_{a,b}$, $J=0$ and the printed bound holds. | On $\{0,1\}\cup[2,3]\cup\{4\}\cup\cdots$ we have $e_z(1,0)=1+z$, and the curve is unbounded. | `lemma_5_1_counterexample`, `lemma_5_1_periodic`, `lemma_5_1_regular` |
| Theorem 5.2 | Assume that $(1+\lvert z\rvert)^JF(z)$ is absolutely integrable on the curve, with $J$ as above for periodic $\mathbb T$, and for every $J$ for regular $\mathbb T$ whose intervals finally have exactly their asymptotic lengths. For discrete regular $\mathbb T$ no such condition is needed. | For the time scale in the previous row and $F(z)=1/z^2$, all printed conditions hold. The integral (5.2) has the value $1/2$ at $t=1$, but every rd-continuous function of exponential order with the transform $F$ has the value $1$ there. | `theorem_5_2_counterexample`, `theorem_5_2_periodic`, `theorem_5_2_regular`, `theorem_5_2_discrete` |
| Theorem 5.2, assumptions on $\mathbb T$ and $F$ | $\mathbb T$ is regular with bounded graininess and has infinitely many maximal intervals. $F$ is analytic on the closed region $\overline{\mathrm{Re}}_m(z)\ge c$ and tends to $0$ there. | The curve belongs to a single inequality (3.2). Our proof uses the values of $F$ on the curve. The classical case $\mathbb T=\mathbb R$ is not covered by our parametrization of the curve. | `Admissible` |
| Theorem 5.2, order of $f$ | $f$ has exponential order $c$ for periodic $\mathbb T$, and every order $c'>c$ for regular $\mathbb T$. | From the bounds for Lemma 5.1. | `theorem_5_2_periodic`, `theorem_5_2_regular` |
| Example 5.1, equation for $x_0$ | The equation is $ax+\log\lvert1+bx\rvert=0$. If $\log(b/a)\le1+a/b$, there is no growth for any $x<0$. Otherwise it has two roots $x_1<x_2<-2/b$ among the negative numbers, and for $x<0$ with $x\ne-1/b$ the exponential function decays for $x<x_1$ and for $x>x_2$, and grows for $x_1<x<x_2$. | Without the absolute value the logarithm is not defined for $x<-1/b$. The paper has growth on all of $(x_0,-2/b]$, but between $x_2$ and $-2/b$ the function decays. | `example_5_1_trivial`, `example_5_1_roots`, `example_5_1_decay`, `example_5_1_blowup` |
| Example 5.1, series | On $\mathbb P_{a,b}$ the series converges absolutely for $t>0$, and its transform is $F$, if $\lvert x\rvert\le1$ and all poles are regressive. If $0$ is right-scattered, as on $h\mathbb Z$, the terms for $x=0$ tend to infinity at $t=\sigma(0)$. | $\lvert e_p(t,0)\rvert\le K/\lvert p\rvert$ on $\mathbb P_{a,b}$ for fixed $t>0$. | `example_5_1_summable`, `example_5_1_series`, `example_5_1_diverges` |

## Proofs repaired

| Place | Repair | Lean |
| --- | --- | --- |
| Section 2, absolute convergence | $\int e^{-\alpha t}\Delta t\le\int e^{-\alpha t}\,dt$ has the wrong direction, since $e^{-\alpha t}$ decreases. We bound the integrand by $e^{-\alpha\sigma(t)}$, which has a finite $\Delta$-integral on every time scale. | `integrableOn_kernel`, `convergesAbs_of_gap` |
| Section 3.1, representatives | One periodic time scale for each ergodic component, with one interval of length $\mu^*$ in each period. The two regions are computed, and Lemma 3.1 is not used. | `periodic_region`, `section_3_1_representative` |
| Lemma 5.1 | Cases 1 and 2 take bounds that hold for each $z$ as bounds that hold for all $z$ on the curve. The new proof counts the factors $1+mz$ in incomplete periods. | `lemma_5_1_periodic` |
| Theorem 5.2, contour | The curve is the pair of graphs $y=\pm Y(x)$. The two parts cancel where $Y=0$, so one proof covers the simply and the multiply connected case, also if the curve contains a saddle. | `sqrtAnalyticAt_height`, `integral_outer`, `cauchy_curve` |
| Theorem 5.2, interchange of the integrals | From the corrected bound, for all contours and bounds with the needed integrability. | `inversion_core` |
| Example 5.1, sum over infinitely many poles | From the partial fraction series of $F$, which comes from a Fourier series, and an interchange of sum and integral. | `hasSum_F51`, `example_5_1_series` |

## Smaller points

- Section 1.3: $\eta_0$ is used as the lower limit of an integral and as a threshold. The averages over $[t_0,t]$ do not need a second lower limit.
- Section 3: the limit of the mean visit times along the ends of the runs is an upper limit in general.
- Example 3.1: the text chooses $\alpha=\frac14$; the figures and the later computation use $\alpha=\frac12$.
- Example 3.1: cancelling $\alpha c-(\sqrt2-1)/2$ in $\delta_1$ is harmless. At $\alpha c=(\sqrt2-1)/2$ the equation for $\delta$ has lower degree, and $\delta_1$ still solves it (`example_3_1_solutions`).
- Example 3.2: the function printed for $\mathbb T_2$ is $f$, while the one for $\mathbb T_1$ is $f^2$.
- Example 3.3, Figure 7: the labels of the regions for the components of $1$ and $5$ seem to be interchanged. The definition of $\mathbb T_3$ should start with $m=1$.
- Example 3.3, $\mathbb T_4$: the text exchanges the counts of the $1$'s and the $.3$'s, and prints $3$ for $.3$. The counts $.569\cdot10^{n+1}$ belong to $.3$. In the partial frequencies $\vec p_1^{\,n}$ and $\vec p_2^{\,n}$ the count of the $1$'s is $.049\cdot10^{n+2}$, printed with $10^{n+1}$.
- Section 4: if $\mathbb T^+$ and $\mathbb T^-$ have the same graininesses and frequencies and $c^+=c^-$, the two regions are disjoint (`section_4_symmetric`).
- Example 5.1: the poles are $-(n+\frac12)^2\pi^2$ for $n\ge0$, and the residues are printed with $n-\frac12$, that is, for $n\ge1$ (`cosh_sqrt_eq_zero_iff`, `residue_pole`).
- Appendix: at a point that is left-dense and right-scattered the printed quotient gives the derivative from the left. The usual definition is $f^\Delta(t)=\lim_{s\to t}\bigl(f(\sigma(t))-f(s)\bigr)/(\sigma(t)-s)$, which TimeScales uses.
- The corrections to Definitions 1.4 and 1.5 are those of the [companion formalization](https://github.com/John-M-Davis-Baylor/ergodic-psw-lean/blob/main/notes/corrections.md).

## Found while going through the text again

These were checked by hand, not in Lean.

- (2.2): with the exponent $1/\sum_{p\le n}s_p$ on the products it becomes equivalent to (2.1).
- Section 3.1: the sums that count the visits to $m_r$ run to $n_t^k$, not to $t$. Integer weights need rational frequencies.
- Example 3.1: the level equation has also the negative double root $\delta=-\alpha/(1+2\alpha c)$. The two saddles are approximately $-7.4320$ and $-1.0680$, in this order.
- Example 3.3, $\mathbb T_3$: the index $m$ is used twice. The four middle cases depend on $n$ modulo $4$.
- Example 3.3, $\mathbb T_4$: the printed floors are too large by $1$, since $.56\overline{9}=.57$. The first $10^{n+1}$ terms contain $57\cdot10^{n-1}-1$ terms $.3$ and $5\cdot10^{n-1}-1$ terms $1$.
- (5.2): the second integral must be taken over the part of $C_R$ on the curve. Over the closed contour $C_R$ it is $0$, since the integrand is analytic inside.
- Theorem 5.2, Case 1: on the horizontal sides the lower bound for $\lvert s-z\rvert$ is $y-\lvert\mathrm{Im}\,s\rvert$.
- Figure 10, bottom: the outer curve must be clockwise and the inner curves counterclockwise. The printed arrows give $-F(s)$.
- Example 5.1: the conditions of Theorem 5.2 are different from those of Ahrendt, not weaker in general. The order condition can be dropped on discrete regular time scales and on $\mathbb P_{a,b}$.
- Appendix: right-dense continuous functions have antiderivatives. Regulated functions have them only up to countably many points.
