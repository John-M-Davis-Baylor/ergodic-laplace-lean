/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Example32

/-!
# Example 5.1, first part: when does `e_x(t, 0)` decay on `P_{a,b}`?

For real `x` let `rateP a b x = a x + log |1 + b x|`, the growth over one period.

## Main statements

* `example_5_1_decay`, `example_5_1_blowup`: for `x ≠ -1/b`, `e_x(t, 0)` decays exponentially if
  `rateP a b x < 0`, and grows exponentially if `rateP a b x > 0`.
* `example_5_1_trivial`: if `log (b/a) ≤ 1 + a/b`, then `rateP a b x ≤ 0` for all `x < 0`, with
  equality at most at `x = -1/a - 1/b`.
* `example_5_1_roots`: if `log (b/a) > 1 + a/b`, there are two negative roots `x₁ < x₂ < -2/b`, and
  for `x < 0` the exponential function grows exactly for `x₁ < x < x₂`.
* `example_5_1_P_2_60`, `example_5_1_P_2_3`: `e_{-π²/4}(t, 0)` grows on `P_{2,60}` and decays on
  `P_{2,3}`.

The paper has the equation `a x₀ + Log (1 + b x₀) = 0` without an absolute value, and it says that
`e_x` blows up unless `-2/b < x < 0` or `x < x₀`. For `x₂ < x ≤ -2/b` it decays too.
-/

open Set Filter Topology

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW

variable {a b : ℝ}

/-- The growth of `log |e_x|` over one period of `P_{a,b}`. -/
noncomputable def rateP (a b x : ℝ) : ℝ := a * x + Real.log |1 + b * x|

theorem region_pab_real (x : ℝ) (hx : 1 + b * x ≠ 0) :
    Real.exp (a * x) * ‖(1 : ℂ) + (b : ℂ) * (x : ℂ)‖ = Real.exp (rateP a b x) := by
  have h : (1 : ℂ) + (b : ℂ) * (x : ℂ) = ((1 + b * x : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, rateP, Real.exp_add, Real.exp_log (abs_pos.2 hx)]

/-- **Example 5.1**: exponential decay. -/
theorem example_5_1_decay (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : 1 + b * x ≠ 0)
    (h : rateP a b x < 0) : ∃ α > 0, ∀ᶠ t in atTopT (pab a b ha hb).T,
      ‖(pab a b ha hb).T.deltaExp (fun _ ↦ (x : ℂ)) t 0‖ ≤ Real.exp (-α * t) := by
  have h1 : (x : ℂ) ∈ S (pab a b ha hb).T := by
    rw [pab_region ha hb]
    change Real.exp (a * (x : ℂ).re) * ‖(1 : ℂ) + (b : ℂ) * (x : ℂ)‖ < 1
    rw [Complex.ofReal_re, region_pab_real x hx]
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 h
  set D := (pab a b ha hb).D
  have h0 : D.t 0 = 0 := grainSeq_zero _
  rcases (D.mem_S_iff _).1 h1 with h2 | ⟨α, hα, h2⟩
  · obtain ⟨n, h3, h4⟩ := h2.exists
    have h5 : D.g n = (if n % 2 = 0 then a else b, decide (n % 2 = 0)) := GrainSeq.D_g _ n
    have h6 : D.s n = b := by
      have e1 : (D.g n).1 = D.s n := rfl
      have e2 : (D.g n).2 = false := h3
      rw [h5] at e1 e2
      simp only [decide_eq_false_iff_not] at e2
      rw [← e1, ite_eq_right e2]
    rw [h6] at h4
    exact absurd (by exact_mod_cast h4) hx
  · obtain ⟨N, hN⟩ := eventually_atTop.1 h2
    refine ⟨α, hα, eventually_atTopT_iff.2 ⟨D.t N, fun t ht hNt ↦ ?_⟩⟩
    have h3 := D.integral_le _ hN ht hNt
    rw [h0, sub_zero] at h3
    rw [norm_deltaExp (isRdContinuous_const _ _) ht (h0 ▸ D.mem 0)]
    exact Real.exp_le_exp.2 h3

/-- **Example 5.1**: exponential growth. -/
theorem example_5_1_blowup (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : 1 + b * x ≠ 0)
    (h : 0 < rateP a b x) : ∃ α > 0, ∀ᶠ t in atTopT (pab a b ha hb).T,
      Real.exp (α * t) ≤ ‖(pab a b ha hb).T.deltaExp (fun _ ↦ (x : ℂ)) t 0‖ := by
  have hT0 : (0 : ℝ) ∈ (pab a b ha hb).T := (isT0_grainSeq _).zero_mem
  have h1 : (x : ℂ) ∈ convRegion (pab a b ha hb).T 0 := by
    rw [example_3_2_region₁ ha hb le_rfl]
    change Real.exp (a * 0) * (1 + b * 0) ^ 1 <
      Real.exp (a * (x : ℂ).re) * ‖(1 : ℂ) + (b : ℂ) * (x : ℂ)‖ ^ 1
    rw [Complex.ofReal_re, pow_one, pow_one, region_pab_real x hx]
    simpa using h
  obtain ⟨-, α, hα, h2⟩ := mem_convRegion.1 h1
  refine ⟨α, hα, ?_⟩
  filter_upwards [h2, PSW.eventually_mem_atTopT _, eventually_ge_atTopT _ 1] with t h3 ht ht1
  have h4 := norm_ratio hT0 0 (x : ℂ) ht (by linarith)
  have h5 : (pab a b ha hb).T.deltaExp (fun _ ↦ ((0 : ℝ) : ℂ)) t 0 = 1 := by
    rw [Complex.ofReal_zero]; exact TimeScale.deltaExp_zero (T := (pab a b ha hb).T) t 0
  have h6 : 0 < ‖(pab a b ha hb).T.deltaExp (fun _ ↦ (x : ℂ)) t 0‖ :=
    norm_pos_iff.2 (TimeScale.deltaExp_ne_zero _ _ _ _)
  rw [h5, norm_one, div_eq_iff h6.ne'] at h4
  have h7 : 1 ≤ Real.exp (-(α * t)) * ‖(pab a b ha hb).T.deltaExp (fun _ ↦ (x : ℂ)) t 0‖ := by
    rw [h4]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h6.le
    nlinarith
  rwa [Real.exp_neg, inv_mul_eq_div, one_le_div (Real.exp_pos _)] at h7

/-! ### The sign of the growth rate for `x < 0` -/

/-- `rateP` in the variable `u = -(1 + b x)`, for `x < -1/b`. -/
theorem rateP_left (hb : 0 < b) {x : ℝ} (hx : x < -1 / b) :
    rateP a b x = -a / b - a / b * (-(1 + b * x)) + Real.log (-(1 + b * x)) := by
  have h : 1 + b * x < 0 := by rw [lt_div_iff₀ hb] at hx; linarith
  rw [rateP, abs_of_neg h]
  field_simp; ring

theorem rateP_neg_of_gt (ha : 0 < a) (hb : 0 < b) {x : ℝ} (h1 : -2 / b ≤ x) (h2 : x < 0) :
    rateP a b x < 0 := by
  rw [div_le_iff₀ hb] at h1
  have h3 : |1 + b * x| ≤ 1 := abs_le.2 ⟨by linarith, by nlinarith⟩
  have h4 := Real.log_nonpos (abs_nonneg _) h3
  have := mul_neg_of_pos_of_neg ha h2
  unfold rateP; linarith

/-- The maximum of the growth rate to the left of `-1/b`. -/
theorem rateP_le (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : x < -1 / b) :
    rateP a b x ≤ Real.log (b / a) - 1 - a / b ∧
      (x ≠ -1 / a - 1 / b → rateP a b x < Real.log (b / a) - 1 - a / b) := by
  have h : 0 < -(1 + b * x) := by rw [lt_div_iff₀ hb] at hx; linarith
  set u := -(1 + b * x) with hu
  have hlog : Real.log u = Real.log (a / b * u) + Real.log (b / a) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  rw [rateP_left hb hx, ← hu, hlog]
  have hp : 0 < a / b * u := by positivity
  have h1 := Real.log_le_sub_one_of_pos hp
  constructor
  · rw [neg_div]; linarith
  · intro hne
    have h2 : a / b * u ≠ 1 := fun h3 ↦ hne (by
      rw [hu] at h3; field_simp at h3 ⊢; linarith)
    have h3 := Real.log_lt_sub_one_of_pos hp h2
    rw [neg_div]; linarith

/-- **Example 5.1, case (1)**: no root, except for a double root in the case of equality. -/
theorem example_5_1_trivial (ha : 0 < a) (hb : 0 < b) (h : Real.log (b / a) ≤ 1 + a / b) {x : ℝ}
    (hx : x < 0) :
    rateP a b x ≤ 0 ∧ (x ≠ -1 / a - 1 / b → rateP a b x < 0) := by
  rcases lt_or_ge x (-1 / b) with h1 | h1
  · obtain ⟨h2, h3⟩ := rateP_le ha hb h1
    exact ⟨by linarith, fun h4 ↦ by linarith [h3 h4]⟩
  · have h2 := rateP_neg_of_gt (a := a) ha hb (x := x)
      ((div_le_div_of_nonneg_right (by norm_num) hb.le).trans h1) hx
    exact ⟨h2.le, fun _ ↦ h2⟩

/-- **Example 5.1, case (2)**: two roots `x₁ < x₂`, both to the left of `-2/b`. For negative `x` the
exponential function grows if `x₁ < x < x₂` and decays if `x < x₁` or `x₂ < x`. -/
theorem example_5_1_roots (ha : 0 < a) (hb : 0 < b) (h : 1 + a / b < Real.log (b / a)) :
    ∃ x₁ x₂, x₁ < x₂ ∧ x₂ < -2 / b ∧ rateP a b x₁ = 0 ∧ rateP a b x₂ = 0 ∧
      (∀ x, x < x₁ → rateP a b x < 0) ∧ (∀ x, x₁ < x → x < x₂ → 0 < rateP a b x) ∧
      ∀ x, x₂ < x → x < 0 → 1 + b * x ≠ 0 → rateP a b x < 0 := by
  set c := -1 / a - 1 / b with hc
  have hcb : c < -1 / b := by
    have : 0 < 1 / a := by positivity
    rw [hc, neg_div, neg_div]; linarith
  have hpos : ∀ x : ℝ, x < -1 / b → 0 < -(1 + b * x) := fun x hx ↦ by
    have := (lt_div_iff₀ hb).1 hx; linarith
  -- `rateP` is strictly concave to the left of `-1/b`
  have hconc : StrictConcaveOn ℝ (Iio (-1 / b)) (rateP a b) := by
    refine ⟨convex_Iio _, fun x hx y hy hxy p q hp hq hpq ↦ ?_⟩
    have hx : x < -1 / b := hx
    have hy : y < -1 / b := hy
    have h1 := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 (hpos x hx)) (mem_Ioi.2 (hpos y hy))
      (fun h ↦ hxy (mul_left_cancel₀ hb.ne' (add_left_cancel (neg_injective h)))) hp hq hpq
    have h2 : p • x + q • y < -1 / b := (convex_Iio (-1 / b)) hx hy hp.le hq.le hpq
    rw [rateP_left hb hx, rateP_left hb hy, rateP_left hb h2]
    have h3 : -(1 + b * (p • x + q • y)) = p • -(1 + b * x) + q • -(1 + b * y) := by
      simp only [smul_eq_mul]
      linear_combination hpq
    rw [h3]
    simp only [smul_eq_mul] at h1 ⊢
    linear_combination h1 + (-a / b) * hpq
  have hcont : ContinuousOn (rateP a b) (Iio (-1 / b)) := fun x hx ↦ by
    have := hpos x hx
    refine ContinuousAt.continuousWithinAt ?_
    unfold rateP
    exact (by fun_prop : ContinuousAt (fun x ↦ a * x) x).add
      ((by fun_prop : ContinuousAt (fun x ↦ |1 + b * x|) x).log
        (abs_pos.2 (by linarith)).ne')
  have hgc : 0 < rateP a b c := by
    have h1 := hpos c hcb
    rw [rateP_left hb hcb]
    have h2 : -(1 + b * c) = b / a := by rw [hc]; field_simp; ring
    rw [h2, neg_div, show a / b * (b / a) = 1 by field_simp]
    linarith
  have hab : a < b := by
    have h1 : 0 < Real.log (b / a) := by have : 0 < a / b := by positivity
                                         linarith
    have h2 := (Real.log_pos_iff (by positivity)).1 h1
    rwa [one_lt_div ha] at h2
  have hc2 : c < -2 / b := by
    have : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
    have e : -2 / b = -(1 / b) - 1 / b := by ring
    rw [hc, e, neg_div]; linarith
  have h21 : -2 / b < -1 / b := div_lt_div_of_pos_right (by norm_num) hb
  -- a point far to the left with a negative value
  obtain ⟨w, hwc, hw⟩ : ∃ w < c, rateP a b w < 0 := by
    set v := max (b / a) (2 * b / a * (|Real.log (2 * b / a)| + 1)) + 1 with hv
    have hv1 : b / a < v := (le_max_left _ _).trans_lt (lt_add_one _)
    have hv2 : 2 * b / a * (|Real.log (2 * b / a)| + 1) < v :=
      (le_max_right _ _).trans_lt (lt_add_one _)
    have hv0 : 0 < v := lt_trans (by positivity) hv1
    have e1 : -(1 + b * ((-1 - v) / b)) = v := by field_simp; ring
    have e2 : (-1 - v) / b < c := by
      rw [hc, sub_div, neg_div, neg_div]
      have : 1 / a < v / b := by
        rw [lt_div_iff₀ hb, one_div_mul_eq_div]; exact hv1
      linarith
    refine ⟨(-1 - v) / b, e2, ?_⟩
    rw [rateP_left hb (e2.trans hcb), e1]
    have h1 : Real.log v = Real.log (a / (2 * b) * v) + Real.log (2 * b / a) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    have h2 := Real.log_le_sub_one_of_pos (show 0 < a / (2 * b) * v by positivity)
    have h3 : |Real.log (2 * b / a)| + 1 < a / (2 * b) * v := by
      have := mul_lt_mul_of_pos_left hv2 (show 0 < a / (2 * b) by positivity)
      rwa [← mul_assoc, show a / (2 * b) * (2 * b / a) = 1 by field_simp, one_mul] at this
    have h4 : a / b * v = 2 * (a / (2 * b) * v) := by field_simp
    have h5 := le_abs_self (Real.log (2 * b / a))
    have h6 : 0 < a / b := by positivity
    rw [h1, h4, neg_div]
    linarith
  obtain ⟨x₁, hx₁, hr₁⟩ := intermediate_value_Icc hwc.le
    (hcont.mono fun x hx ↦ mem_Iio.2 (hx.2.trans_lt hcb)) ⟨hw.le, hgc.le⟩
  obtain ⟨x₂, hx₂, hr₂⟩ := intermediate_value_Icc' hc2.le
    (hcont.mono fun x hx ↦ mem_Iio.2 (hx.2.trans_lt h21))
    ⟨(rateP_neg_of_gt ha hb le_rfl (div_neg_of_neg_of_pos (by norm_num) hb)).le, hgc.le⟩
  have h1c : x₁ < c := lt_of_le_of_ne hx₁.2 fun h ↦ by rw [h] at hr₁; linarith
  have h2c : c < x₂ := lt_of_le_of_ne hx₂.1 fun h ↦ by rw [← h] at hr₂; linarith
  have h22 : x₂ < -2 / b := lt_of_le_of_ne hx₂.2 fun h ↦ by
    have := rateP_neg_of_gt (a := a) ha hb (x := -2 / b) le_rfl
      (div_neg_of_neg_of_pos (by norm_num) hb)
    rw [← h] at this; linarith
  -- a point between two others
  have hmid : ∀ {x y z : ℝ}, x < y → y < z → z < -1 / b →
      min (rateP a b x) (rateP a b z) < rateP a b y := fun {x y z} h1 h2 h3 ↦
    hconc.lt_on_openSegment (mem_Iio.2 ((h1.trans h2).trans h3)) (mem_Iio.2 h3) (h1.trans h2).ne
      (by rw [openSegment_eq_Ioo (h1.trans h2)]; exact ⟨h1, h2⟩)
  refine ⟨x₁, x₂, h1c.trans h2c, h22, hr₁, hr₂, fun x hx ↦ ?_, fun x h1 h2 ↦ ?_,
    fun x h1 h2 h3 ↦ ?_⟩
  · have := hmid hx h1c hcb
    rw [hr₁, min_lt_iff] at this
    exact this.resolve_right (not_lt.2 hgc.le)
  · have := hmid h1 h2 (h22.trans h21)
    rwa [hr₁, hr₂, min_self] at this
  · rcases lt_or_ge x (-1 / b) with h4 | h4
    · have := hmid h2c h1 h4
      rw [hr₂, min_lt_iff] at this
      exact this.resolve_left (not_lt.2 hgc.le)
    · exact rateP_neg_of_gt ha hb (h21.le.trans h4) h2

/-! ### The two numerical claims -/

theorem example_5_1_P_2_60 : 0 < rateP 2 60 (-(Real.pi ^ 2 / 4)) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have h3 : Real.pi ^ 2 < 9.87 := by nlinarith
  have h4 : 9.869 < Real.pi ^ 2 := by nlinarith
  have h5 : |1 + 60 * -(Real.pi ^ 2 / 4)| = 15 * Real.pi ^ 2 - 1 := by
    rw [abs_of_neg (by linarith)]; ring
  rw [rateP, h5]
  have h6 : Real.pi ^ 2 / 2 < Real.log (15 * Real.pi ^ 2 - 1) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have e1 := Real.exp_one_lt_d9
    have e2 : Real.exp (Real.pi ^ 2 / 2) ≤ Real.exp 5 * Real.exp (-(13 / 200)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have e3 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have e4 : Real.exp (-(13 / 200)) ≤ 1 / (1 + 13 / 200) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (13 / 200)])
    have e5 : Real.exp 1 ^ 5 < 149 := by
      calc Real.exp 1 ^ 5 < 2.7182818286 ^ 5 := by gcongr
        _ < 149 := by norm_num
    calc _ ≤ Real.exp 5 * Real.exp (-(13 / 200)) := e2
      _ ≤ 149 * (1 / (1 + 13 / 200)) := by rw [e3]; gcongr
      _ < 15 * Real.pi ^ 2 - 1 := by norm_num; linarith
  linarith

theorem example_5_1_P_2_3 : rateP 2 3 (-(Real.pi ^ 2 / 4)) < 0 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have h3 : Real.pi ^ 2 < 9.87 := by nlinarith
  have h4 : 9.869 < Real.pi ^ 2 := by nlinarith
  have h5 : |1 + 3 * -(Real.pi ^ 2 / 4)| = 3 / 4 * Real.pi ^ 2 - 1 := by
    rw [abs_of_neg (by linarith)]; ring
  rw [rateP, h5]
  have h6 := Real.log_le_sub_one_of_pos (show 0 < (3 / 4 * Real.pi ^ 2 - 1) / 2 by linarith)
  rw [Real.log_div (by linarith) two_ne_zero] at h6
  linarith [Real.log_two_lt_d9]

end ErgodicLaplace
