/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Example31
import ErgodicLaplace.Example33

/-!
# Section 3: details of the examples

## Main statements

* `not_hasLaplace_of_component`: divergence where (3.2) fails strictly for one ergodic component.
* `complement_single_convex`: for `ℝ` and `hℤ` the complement of the region is connected.
* `example_3_1_all_solutions`: all real solutions `δ` of the level equation, with the double root
  `-α/(1 + 2αc)`, for which the saddle is the point `c` itself (`example_3_1_double_root`).
* `example_3_1_saddle_decimals`: the two saddles are approximately `-7.4320` and `-1.0680`.
* `example_3_3_T4_counts`: the exact numbers of `.3`, `1`, `21` among the first `10^(n+1)` terms.
* `example_3_3_T4_not_nested`: the regions of the components of `1` and of `21` are not nested, and
  at the two points that show this the transform of `e_c(t, 0)` diverges.
-/

open Set Filter Topology

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW
open BPCh3 (IsT0 HasLaplace laplaceKernel)

/-! ### Divergence outside one of the regions -/

/-- If `z` strictly violates the inequality (3.2) for one ergodic component, the transform of
`e_c(t, 0)` diverges at `z`, even conditionally. -/
theorem not_hasLaplace_of_component {T : TimeScale} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ × Bool} {l : ℕ → ι} (hT : Forward T) (D : Decomposition T) (h0 : D.t 0 = 0)
    (hl : ∀ n, D.g n = m (l n)) (hm : ∀ k, 0 < (m k).1) {p : ℕ} (hp : 0 < p)
    {P : Fin p → ι → ℝ} (B : Blocks l p P) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hz : T.IsRegressive (fun _ ↦ z)) {r : Fin p}
    (hr : 0 < pair (fun k ↦ gapWeight c z (m k)) (P r)) (X : ℂ) :
    ¬HasLaplace T (fun t ↦ T.deltaExp (fun _ ↦ (c : ℂ)) t 0) z X := by
  set w : ι → ℝ := fun k ↦ gapWeight c z (m k)
  set C : ℝ := ∑ k, (m k).1
  have hC : ∀ k, (m k).1 ≤ C := fun k ↦
    Finset.single_le_sum (f := fun k ↦ (m k).1) (fun k _ ↦ (hm k).le) (Finset.mem_univ k)
  have hC0 : 0 < C := (hm (l 0)).trans_le (hC _)
  have ht : ∀ n, D.t n ≤ n * C := fun n ↦ by
    have h1 := D.sum_s n
    rw [h0, sub_zero] at h1
    rw [← h1]
    calc ∑ i ∈ Finset.range n, D.s i ≤ ∑ _i ∈ Finset.range n, C :=
          Finset.sum_le_sum fun i _ ↦ by
            have : D.s i = (m (l i)).1 := by rw [← hl i]; rfl
            rw [this]; exact hC _
      _ = n * C := by simp
  have h1 : ∀ᶠ j in atTop, pair w (P r) / 2 < pair w (cfreq l (B.N (p * j + r))) :=
    (((continuous_pair w).tendsto _).comp (B.tendsto r)).eventually_const_lt (half_lt_self hr)
  refine not_hasLaplace_of_gap hT hc hz (ε := pair w (P r) / 2 / C) (by positivity) ?_ X
  rw [atTopT, frequently_inf_principal, frequently_atTop]
  intro R
  have h2 := (D.tendsto.comp (B.tendsto_N hp r))
  obtain ⟨j, h3, h4, h5, h6⟩ := (h1.and ((h2.eventually_ge_atTop R).and
    ((h2.eventually_gt_atTop 0).and ((B.tendsto_N hp r).eventually_gt_atTop 0)))).exists
  set n := B.N (p * j + r)
  change 0 < D.t n at h5
  refine ⟨D.t n, h4, D.mem n, ?_⟩
  have h7 := integral_gap_eq_sum D c z n
  rw [h0, Finset.sum_congr rfl fun i _ ↦ (by rw [hl i] : _ = w (l i)), sum_label_eq l w h6] at h7
  rw [gap_eq, h7, div_le_iff₀ hC0, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ h5]
  have hn : (0 : ℝ) < n := by exact_mod_cast h6
  calc pair w (P r) / 2 * D.t n ≤ pair w (P r) / 2 * (n * C) := by gcongr; exact ht n
    _ ≤ n * pair w (cfreq l n) * C := by nlinarith [mul_pos hn hC0]

/-! ### Section 3.2: regions for a single graininess -/

/-- For a single graininess, as for `ℝ` and `hℤ`, the complement of the region is convex, so it is
connected: a half plane or a disk. -/
theorem complement_single_convex {c h : ℝ} (hh : 0 < h) :
    Convex ℝ {z : ℂ | c < z.re}ᶜ ∧
      Convex ℝ {z : ℂ | ‖1 + (h : ℂ) * c‖ < ‖1 + (h : ℂ) * z‖}ᶜ := by
  constructor
  · have : {z : ℂ | c < z.re}ᶜ = {z : ℂ | z.re ≤ c} := by ext z; simp
    rw [this]; exact convex_halfSpace_re_le c
  · have h0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have : {z : ℂ | ‖1 + (h : ℂ) * c‖ < ‖1 + (h : ℂ) * z‖}ᶜ =
        Metric.closedBall (-(h : ℂ)⁻¹) (‖1 + (h : ℂ) * c‖ / h) := by
      ext z
      have h1 : 1 + (h : ℂ) * z = h * (z - -(h : ℂ)⁻¹) := by field_simp; ring
      rw [mem_compl_iff, mem_ofPred_eq, not_lt, mem_closedBall_iff_norm, le_div_iff₀ hh, h1,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le, mul_comm]
    rw [this]; exact convex_closedBall _ _

/-! ### Example 3.1 -/

/-- **Example 3.1, all real solutions of the level equation**, of any sign: the factor
`(δ - α)² - 4αδ(1 + cα)(1 + cδ)` with the roots `δ₁`, `δ₂`, and the square of
`(1 + 2αc)δ + α`. -/
theorem example_3_1_all_solutions {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (δ : ℝ) :
    16 * δ ^ 2 * α ^ 2 * (1 + c * δ) ^ 2 * (1 + c * α) ^ 2 = (δ - α) ^ 4 ↔
      (δ - α) ^ 2 - 4 * α * δ * ((1 + c * α) * (1 + c * δ)) = 0 ∨ δ = -α / (1 + 2 * α * c) := by
  have h1 : 0 < 1 + 2 * α * c := by positivity
  have h2 : (δ - α) ^ 4 - 16 * δ ^ 2 * α ^ 2 * (1 + c * δ) ^ 2 * (1 + c * α) ^ 2 =
      ((δ - α) ^ 2 - 4 * α * δ * ((1 + c * α) * (1 + c * δ))) * ((1 + 2 * α * c) * δ + α) ^ 2 := by
    ring
  rw [eq_comm, ← sub_eq_zero, h2, mul_eq_zero, sq_eq_zero_iff, eq_div_iff h1.ne']
  exact or_congr Iff.rfl ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At the double root the formula for the saddle gives the point `c`, so the level equation holds
trivially there. This `δ` is negative, so it does not belong to a time scale. -/
theorem example_3_1_double_root {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    -α / (1 + 2 * α * c) < 0 ∧
      -(α + -α / (1 + 2 * α * c)) / (2 * α * (-α / (1 + 2 * α * c))) = c := by
  have h1 : 0 < 1 + 2 * α * c := by positivity
  refine ⟨div_neg_of_neg_of_pos (by linarith) h1, ?_⟩
  field_simp
  ring

/-- **Example 3.1**: the two saddles for `α = 1/2`, `c = 1/4` in decimals. -/
theorem example_3_1_saddle_decimals :
    |-(1 / 2 + delta1 (1 / 2) (1 / 4)) / (2 * (1 / 2) * delta1 (1 / 2) (1 / 4)) - (-7.4320)| <
        0.0001 ∧
      |-(1 / 2 + delta2 (1 / 2) (1 / 4)) / (2 * (1 / 2) * delta2 (1 / 2) (1 / 4)) - (-1.0680)| <
        0.0001 := by
  obtain ⟨-, -, -, -, h1, h2⟩ := example_3_1_numbers
  have h3 : 1.41421356 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h4 : √2 < 1.41421357 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [h1, h2]
  constructor
  · have h5 : 0 < -36 * √2 + 52 := by linarith
    rw [abs_lt, lt_sub_iff_add_lt, lt_div_iff₀ h5, sub_lt_iff_lt_add, div_lt_iff₀ h5]
    constructor <;> linarith
  · have h5 : 0 < 36 * √2 + 52 := by linarith
    rw [show (36 * √2 + 59) / (-36 * √2 - 52) = -((36 * √2 + 59) / (36 * √2 + 52)) by
      rw [← div_neg]; congr 1; ring]
    have h6 : 1.0679 < (36 * √2 + 59) / (36 * √2 + 52) := by rw [lt_div_iff₀ h5]; linarith
    have h7 : (36 * √2 + 59) / (36 * √2 + 52) < 1.0681 := by rw [div_lt_iff₀ h5]; linarith
    rw [abs_lt]
    constructor <;> linarith

/-! ### Example 3.3, `T₄` -/

/-- **Example 3.3, `T₄`, the exact counts.** Among the first `10^(n+1)` terms there are
`57·10^(n-1) - 1` terms `.3`, `5·10^(n-1) - 1` terms `1` and `38·10^(n-1) + 2` terms `21`. -/
theorem example_3_3_T4_counts {n : ℕ} (hn : 1 ≤ n) :
    cnt c4 (10 ^ (n + 1)) 0 = 57 * 10 ^ (n - 1) - 1 ∧
      cnt c4 (10 ^ (n + 1)) 1 = 5 * 10 ^ (n - 1) - 1 ∧
      cnt c4 (10 ^ (n + 1)) 2 = 38 * 10 ^ (n - 1) + 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h : 10 ^ (j + 1 + 1) = 100 * 10 ^ j := by ring
  have h0 := cnt4_0 j 0
  have h1 := cnt4_0 j 1
  have h2 := cnt4_0 j 2
  have hp := Nat.one_le_pow j 10 (by norm_num)
  simp only [w4, dev4, Matrix.cons_val] at h0 h1 h2
  rw [h, Nat.add_sub_cancel]
  zify [show 1 ≤ 57 * 10 ^ j by omega, show 1 ≤ 5 * 10 ^ j by omega]
  push_cast at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The printed decimal `.56999…` is `.57`, so that its product with `10^(n+1)` is the integer
`57·10^(n-1)`, one more than the count. -/
theorem example_3_3_T4_decimal : HasSum (fun k : ℕ ↦ (9 : ℝ) / 10 ^ (k + 3)) (0.57 - 0.56) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 10 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (9 / 1000)
  convert h using 1
  · ext k; rw [pow_add, one_div, inv_pow]; field_simp; norm_num
  · norm_num

/-- **Example 3.3, `T₄`, Figure 9.** For `c = .39` neither of the regions of the components of `21`
(index `0`) and of `1` (index `1`) contains the other: `-1.6` is only in the first, and `-4` only
in the second. At both points the Laplace transform of `e_c(t, 0)` diverges. -/
theorem example_3_3_T4_not_nested :
    (((-8 / 5 : ℝ) : ℂ) ∈ component val4 (fun k ↦ (w4 0 k : ℝ)) (39 / 100) ∧
      ((-8 / 5 : ℝ) : ℂ) ∉ component val4 (fun k ↦ (w4 1 k : ℝ)) (39 / 100)) ∧
    (((-4 : ℝ) : ℂ) ∉ component val4 (fun k ↦ (w4 0 k : ℝ)) (39 / 100) ∧
      ((-4 : ℝ) : ℂ) ∈ component val4 (fun k ↦ (w4 1 k : ℝ)) (39 / 100)) ∧
    ∀ x ∈ ({-8 / 5, -4} : Set ℝ), ∀ X, ¬HasLaplace T4.T
      (fun t ↦ T4.T.deltaExp (fun _ ↦ ((39 / 100 : ℝ) : ℂ)) t 0) (x : ℂ) X := by
  have e1 : |1 + 3 / 10 * (39 / 100 : ℝ)| = 1117 / 1000 := by norm_num [abs_of_pos]
  have e2 : |1 + (39 / 100 : ℝ)| = 139 / 100 := by norm_num [abs_of_pos]
  have e3 : |1 + 21 * (39 / 100 : ℝ)| = 919 / 100 := by norm_num [abs_of_pos]
  have e4 : |1 + 3 / 10 * (-4 : ℝ)| = 1 / 5 := by norm_num [abs_of_neg]
  have e5 : |1 + (-4 : ℝ)| = 3 := by norm_num [abs_of_neg]
  have e6 : |1 + 21 * (-4 : ℝ)| = 83 := by norm_num [abs_of_neg]
  have e7 : |1 + 3 / 10 * (-8 / 5 : ℝ)| = 13 / 25 := by norm_num [abs_of_pos]
  have e8 : |1 + (-8 / 5 : ℝ)| = 3 / 5 := by norm_num [abs_of_neg]
  have e9 : |1 + 21 * (-8 / 5 : ℝ)| = 163 / 5 := by norm_num [abs_of_neg]
  have g0 := growth4_real 0 (39 / 100)
  have g1 := growth4_real 1 (39 / 100)
  have a0 := growth4_real 0 (-4)
  have a1 := growth4_real 1 (-4)
  have b0 := growth4_real 0 (-8 / 5)
  have b1 := growth4_real 1 (-8 / 5)
  rw [e1, e2, e3] at g0 g1
  rw [e4, e5, e6] at a0 a1
  rw [e7, e8, e9] at b0 b1
  simp only [w4, Matrix.cons_val] at g0 g1 a0 a1 b0 b1
  have hb0 : ((-8 / 5 : ℝ) : ℂ) ∈ component val4 (fun k ↦ (w4 0 k : ℝ)) (39 / 100) := by
    refine lt_of_eq_of_lt g0 (lt_of_lt_of_eq ?_ b0.symm); norm_num
  have ha1 : ((-4 : ℝ) : ℂ) ∈ component val4 (fun k ↦ (w4 1 k : ℝ)) (39 / 100) := by
    refine lt_of_eq_of_lt g1 (lt_of_lt_of_eq ?_ a1.symm); norm_num
  have hb1 : growth val4 (fun k ↦ (w4 1 k : ℝ)) ((-8 / 5 : ℝ) : ℂ) <
      growth val4 (fun k ↦ (w4 1 k : ℝ)) ((39 / 100 : ℝ) : ℂ) := by
    refine lt_of_eq_of_lt b1 (lt_of_lt_of_eq ?_ g1.symm); norm_num
  have ha0 : growth val4 (fun k ↦ (w4 0 k : ℝ)) ((-4 : ℝ) : ℂ) <
      growth val4 (fun k ↦ (w4 0 k : ℝ)) ((39 / 100 : ℝ) : ℂ) := by
    refine lt_of_eq_of_lt a0 (lt_of_lt_of_eq ?_ g0.symm); norm_num
  have key : ∀ (x : ℝ) (r r' : Fin 3),
      (x : ℂ) ∈ component val4 (fun k ↦ (w4 r k : ℝ)) (39 / 100) →
      growth val4 (fun k ↦ (w4 r' k : ℝ)) (x : ℂ) <
        growth val4 (fun k ↦ (w4 r' k : ℝ)) ((39 / 100 : ℝ) : ℂ) → ∀ X, ¬HasLaplace T4.T
      (fun t ↦ T4.T.deltaExp (fun _ ↦ ((39 / 100 : ℝ) : ℂ)) t 0) (x : ℂ) X := by
    intro x r r' h1 h2 X
    have hc := asympRegressive_ofReal (c := 39 / 100) (by norm_num) val4_pos
    have hreg := asympRegressive_of_mem (w4_pos r) h1
    have hK : (0 : ℝ) < (![100, 145, 658] r')⁻¹ := by refine inv_pos.2 ?_; fin_cases r' <;> simp
    refine not_hasLaplace_of_component (forward (isT0_grainSeq T4)) T4.D (grainSeq_zero T4)
      labels_T4
      val4_pos three_pos blocks4 (by norm_num)
      (isRegressive_of_mem_component (isT0_grainSeq T4) T4.D (grainSeq_zero T4) labels_T4
        (fun k ↦ (w4_pos r k).ne') h1) (r := r') ?_ X
    have h3 : 0 < pair (fun k ↦ gapWeight (39 / 100) (x : ℂ) (val4 k)) (fun k ↦ (w4 r' k : ℝ)) := by
      obtain ⟨p1, q1⟩ := log_growth hc (fun k ↦ (w4 r' k : ℝ))
      obtain ⟨p2, q2⟩ := log_growth hreg (fun k ↦ (w4 r' k : ℝ))
      rw [← Real.log_lt_log_iff p2 p1, q1, q2] at h2
      rw [pair_gapWeight]
      linarith
    have h4 : pair (fun k ↦ gapWeight (39 / 100) (x : ℂ) (val4 k)) (P4 r') =
        (![100, 145, 658] r')⁻¹ *
          pair (fun k ↦ gapWeight (39 / 100) (x : ℂ) (val4 k)) (fun k ↦ (w4 r' k : ℝ)) := by
      simp only [pair, P4, Finset.mul_sum, mul_assoc]
    rw [h4]
    exact mul_pos hK h3
  refine ⟨⟨hb0, hb1.not_gt⟩, ⟨ha0.not_gt, ha1⟩, ?_⟩
  rintro x (rfl | rfl)
  exacts [key _ 0 1 hb0 hb1, key _ 1 0 ha1 ha0]

end ErgodicLaplace
