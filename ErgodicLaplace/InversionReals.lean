/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.InversionTheorem
import ErgodicLaplace.Residues51

/-!
# Theorem 5.2 for `T = ℝ`

For `T = ℝ` the curve `Re_m(z) = c` is the vertical line `Re z = c`. The line is not the graph of a
function of `Re z`, so this classical case needs its own proof.

## Main statements

* `cauchy_line`: Cauchy's formula for the half plane `Re z ≥ c`.
* `theorem_5_2_reals`: Theorem 5.2 for `T = ℝ`. No weight is needed (`J = 0`).
-/

open Set Filter Topology MeasureTheory TimeScale

open Complex (I)

namespace ErgodicLaplace

open PSW ErgodicPSW
open BPCh3 (IsT0 HasLaplace laplaceKernel)

variable {c : ℝ} {F : ℂ → ℂ} {s : ℂ}

/-! ### Cauchy's formula for a half plane -/

/-- The integral of `1/(z - s)`-type functions over the sides of the square, except for the side on
the line. -/
theorem line_segment_eq (hF : ∀ z : ℂ, c ≤ z.re → AnalyticAt ℂ F z) (hs : c < s.re) {R : ℝ}
    (hR : ‖s‖ < R) :
    I * ∫ y in (-R)..R, F (c + y * I) / ((c + y * I) - s) =
      (∫ x in c..R, F (x + (-R : ℝ) * I) / ((x + (-R : ℝ) * I) - s)) -
        (∫ x in c..R, F (x + R * I) / ((x + R * I) - s)) +
        I * (∫ y in (-R)..R, F (R + y * I) / ((R + y * I) - s)) - 2 * Real.pi * I * F s := by
  have hsR : s.re < R := (Complex.re_le_norm s).trans_lt hR
  have hsi : |s.im| < R := (Complex.abs_im_le_norm s).trans_lt hR
  have hR0 : 0 ≤ R := (norm_nonneg s).trans hR.le
  have hcR : c ≤ R := (hs.trans hsR).le
  have hd := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope F s)
    (c + (-R : ℝ) * I) (R + R * I) (fun z hz ↦ by
      rw [Complex.mem_reProdIm, re_add, im_add, re_add, im_add, uIcc_of_le hcR,
        uIcc_of_le (by linarith)] at hz
      exact (analyticAt_dslope (hF s hs.le) (hF z hz.1.1)).differentiableAt.differentiableWithinAt)
  simp only [re_add, im_add, smul_eq_mul] at hd
  have hrect := integral_rect_inv (a := c) (b := R) (H := R) hs hsR hsi
  -- split each side
  have split : ∀ (γ : ℝ → ℂ) (u v : ℝ), Continuous γ → (∀ x ∈ uIcc u v, c ≤ (γ x).re) →
      (∀ x, γ x ≠ s) → ∫ x in u..v, F (γ x) / (γ x - s) =
        (∫ x in u..v, dslope F s (γ x)) + F s * ∫ x in u..v, 1 / (γ x - s) := by
    intro γ u v hγ hre hne
    have i1 : IntervalIntegrable (fun x ↦ dslope F s (γ x)) volume u v :=
      ContinuousOn.intervalIntegrable fun x hx ↦
        ((analyticAt_dslope (hF s hs.le) (hF _ (hre x hx))).continuousAt.comp
          hγ.continuousAt).continuousWithinAt
    have i2 : IntervalIntegrable (fun x ↦ 1 / (γ x - s)) volume u v :=
      Continuous.intervalIntegrable (continuous_const.div (by fun_prop) fun x ↦
        sub_ne_zero.2 (hne x)) _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 (i2.const_mul _)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have := dslope_split (F := F) (hne x)
    simp only [this, kern]
    ring
  have hcR' : ∀ x ∈ uIcc c R, c ≤ x := fun x hx ↦ by rw [uIcc_of_le hcR] at hx; exact hx.1
  have e1 := split (fun x ↦ x + (-R : ℝ) * I) c R (by fun_prop)
    (fun x hx ↦ by rw [re_add]; exact hcR' x hx)
    (fun x ↦ end_ne (by have := (abs_lt.1 hsi).1; exact this.ne) x)
  have e2 := split (fun x ↦ x + R * I) c R (by fun_prop)
    (fun x hx ↦ by rw [re_add]; exact hcR' x hx)
    (fun x ↦ end_ne (by have := (abs_lt.1 hsi).2; exact this.ne') x)
  have e3 := split (fun y ↦ R + y * I) (-R) R (by fun_prop)
    (fun y _ ↦ by rw [re_add]; exact hcR) (fun y ↦ side_ne hsR.ne' y)
  have e4 := split (fun y ↦ c + y * I) (-R) R (by fun_prop)
    (fun y _ ↦ by rw [re_add]) (fun y ↦ side_ne hs.ne y)
  rw [e1, e2, e3, e4]
  linear_combination -hd - F s * hrect

/-- **Cauchy's formula for the half plane** `Re z ≥ c`: if `F` is holomorphic there,
tends to `0` and
is absolutely integrable on the line, then `(1/2πi) ∫ F(z)/(s - z) dz = F(s)` for `Re s > c`. -/
theorem cauchy_line (hF : ∀ z : ℂ, c ≤ z.re → AnalyticAt ℂ F z)
    (hF0 : ∀ ε > 0, ∃ R, ∀ z : ℂ, c ≤ z.re → R ≤ ‖z‖ → ‖F z‖ ≤ ε) (hs : c < s.re)
    (hint : Integrable fun y : ℝ ↦ F (c + y * I) / (s - (c + y * I))) :
    ∫ y : ℝ, F (c + y * I) / (s - (c + y * I)) = 2 * Real.pi * F s := by
  have hneg : (fun y : ℝ ↦ F (c + y * I) / ((c + y * I) - s)) =
      fun y : ℝ ↦ -(F (c + y * I) / (s - (c + y * I))) := by
    ext y; rw [← div_neg, neg_sub]
  have h1 : Tendsto (fun R : ℝ ↦ I * ∫ y in (-R)..R, F (c + y * I) / ((c + y * I) - s)) atTop
      (𝓝 (I * ∫ y : ℝ, F (c + y * I) / ((c + y * I) - s))) :=
    (intervalIntegral_tendsto_integral (by rw [hneg]; exact hint.neg) tendsto_neg_atTop_atBot
      tendsto_id).const_mul I
  have h2 : Tendsto (fun R : ℝ ↦ I * ∫ y in (-R)..R, F (c + y * I) / ((c + y * I) - s)) atTop
      (𝓝 (-(2 * Real.pi * I * F s))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := hF0 (ε / 20) (by positivity)
    filter_upwards [eventually_ge_atTop (2 * ‖s‖ + 1), eventually_ge_atTop M,
      eventually_ge_atTop |c|, eventually_ge_atTop 1] with R h3 h4 h5 h6
    have hs0 := norm_nonneg s
    have hR0 : 0 < R := by linarith
    have hcR := (abs_le.1 h5)
    -- each side is at most `ε/20 / (R/2) * 2R`
    have side : ∀ (γ : ℝ → ℂ) (u v : ℝ), |v - u| ≤ 2 * R → (∀ x ∈ uIoc u v, c ≤ (γ x).re) →
        (∀ x, R ≤ ‖γ x‖) → ‖∫ x in u..v, F (γ x) / (γ x - s)‖ ≤ ε / 5 := by
      intro γ u v huv hre hn
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 20 / (R / 2))
        fun x hx ↦ ?_).trans ?_
      · rw [norm_div]
        refine div_le_div₀ (by positivity) (hM _ (hre x hx) (h4.trans (hn x))) (by positivity) ?_
        have := norm_sub_norm_le (γ x) s
        linarith [hn x]
      · calc ε / 20 / (R / 2) * |v - u| ≤ ε / 20 / (R / 2) * (2 * R) := by gcongr
          _ = ε / 5 := by field_simp; norm_num
    have hx : ∀ x ∈ uIoc c R, c ≤ x := fun x hx ↦ by rw [uIoc_of_le hcR.2] at hx; exact hx.1.le
    have hle : ∀ z : ℂ, R ≤ |z.im| ∨ R ≤ |z.re| → R ≤ ‖z‖ := fun z hz ↦
      hz.elim (fun h ↦ h.trans (Complex.abs_im_le_norm z)) fun h ↦
        h.trans (Complex.abs_re_le_norm z)
    have hcR2 : |R - c| ≤ 2 * R := abs_le.2 ⟨by linarith, by linarith⟩
    have b1 := side (fun x ↦ x + (-R : ℝ) * I) c R hcR2 (fun x h ↦ by rw [re_add]; exact hx x h)
      (fun x ↦ hle _ (Or.inl (by rw [im_add, abs_neg]; exact le_abs_self R)))
    have b2 := side (fun x ↦ x + R * I) c R hcR2 (fun x h ↦ by rw [re_add]; exact hx x h)
      (fun x ↦ hle _ (Or.inl (by rw [im_add]; exact le_abs_self R)))
    have b3 := side (fun y ↦ R + y * I) (-R) R (by rw [abs_of_nonneg (by linarith)]; linarith)
      (fun y _ ↦ by rw [re_add]; exact hcR.2)
      (fun y ↦ hle _ (Or.inr (by rw [re_add]; exact le_abs_self R)))
    rw [line_segment_eq hF hs (by linarith : ‖s‖ < R), dist_eq_norm, sub_neg_eq_add,
      sub_add_cancel]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    have := norm_sub_le (∫ x in c..R, F (x + (-R : ℝ) * I) / ((x + (-R : ℝ) * I) - s))
      (∫ x in c..R, F (x + R * I) / ((x + R * I) - s))
    linarith
  have h3 := tendsto_nhds_unique h1 h2
  rw [hneg, integral_neg] at h3
  have h4 : I * ((∫ y : ℝ, F (c + y * I) / (s - (c + y * I))) - 2 * Real.pi * F s) = 0 := by
    linear_combination -h3
  exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left Complex.I_ne_zero)

/-! ### The exponential function and the kernel on `ℝ` -/

theorem reals_exp (z : ℂ) (t : ℝ) :
    reals.deltaExp (fun _ ↦ z) t 0 = Complex.exp (z * t) := by
  unfold TimeScale.deltaExp
  congr 1
  have h : (fun u ↦ cylinder (reals.μ u) z) = fun _ ↦ z := by
    ext u; rw [mu_reals, cylinder_zero]
  rw [h, reals.deltaIntegral_const (mem_reals _) (mem_reals _), sub_zero, Complex.real_smul,
    mul_comm]

theorem reals_kernel (z : ℂ) (t : ℝ) : laplaceKernel reals z t = Complex.exp (-z * t) := by
  have h : reals.circleMinus (fun _ ↦ z) = fun _ ↦ -z := by
    ext u; simp [TimeScale.circleMinus]
  rw [laplaceKernel, sigma_reals, h, reals_exp]

theorem forward_reals : Forward reals := ⟨mem_reals 0, by
  rw [coe_reals]; exact not_bddAbove_univ⟩

/-! ### The theorem -/

/-- **The Bromwich integral** over the line `Re z = c`. -/
noncomputable def bromwichLine (c : ℝ) (F : ℂ → ℂ) (t : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, reals.deltaExp (fun _ ↦ (c + y * I : ℂ)) t 0 * F (c + y * I)

theorem norm_exp_line (c y t : ℝ) : ‖Complex.exp ((c + y * I : ℂ) * t)‖ = Real.exp (c * t) := by
  rw [Complex.norm_exp]; simp

/-- **Theorem 5.2 for `T = ℝ`.** Let `F` be holomorphic on `Re z ≥ c`,
tend to `0` there uniformly as
`|z| → ∞` and be absolutely integrable on the line `Re z = c`. Then the Bromwich integral `f` has
the Laplace transform `F` on `Re s > c`. It is continuous and of exponential order `c`. -/
theorem theorem_5_2_reals (hF : ∀ z : ℂ, c ≤ z.re → AnalyticAt ℂ F z)
    (hF0 : ∀ ε > 0, ∃ R, ∀ z : ℂ, c ≤ z.re → R ≤ ‖z‖ → ‖F z‖ ≤ ε)
    (hFi : Integrable fun y : ℝ ↦ F (c + y * I)) :
    (∀ s : ℂ, c < s.re → Inverts reals (bromwichLine c F) F s) ∧
      Continuous (bromwichLine c F) ∧ ExpOrder reals c (bromwichLine c F) := by
  have hnorm : ∀ t y : ℝ, ‖reals.deltaExp (fun _ ↦ (c + y * I : ℂ)) t 0 * F (c + y * I)‖ =
      Real.exp (c * t) * ‖F (c + y * I)‖ := fun t y ↦ by
    rw [norm_mul, reals_exp, norm_exp_line]
  have hbound : ∀ t, ‖bromwichLine c F t‖ ≤
      ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ y : ℝ, ‖F (c + y * I)‖) * Real.exp (c * t) := fun t ↦ by
    rw [bromwichLine, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_) (norm_nonneg
      _)
    simp only [hnorm]
    rw [integral_const_mul, mul_comm]
  have hcont : Continuous (bromwichLine c F) := by
    refine continuous_const.mul (continuous_iff_continuousAt.2 fun t₀ ↦ ?_)
    refine continuousAt_of_dominated (bound := fun y ↦ Real.exp (|c| * (|t₀| + 1)) * ‖F (c + y *
      I)‖)
      (Eventually.of_forall fun t ↦ ?_) ?_ (hFi.norm.const_mul _) (ae_of_all _ fun y ↦ ?_)
    · simp only [reals_exp]
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hFi.1
    · filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
      refine ae_of_all _ fun y ↦ ?_
      rw [hnorm]
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have h1 : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
      have h2 : c * t ≤ |c| * |t| := by rw [← abs_mul]; exact le_abs_self _
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (h2.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg c)))) (norm_nonneg _)
    · simp only [reals_exp]; fun_prop
  refine ⟨fun s hs ↦ ?_, hcont, ⟨‖(2 * Real.pi : ℂ)⁻¹‖ * ∫ y : ℝ, ‖F (c + y * I)‖,
    fun t _ _ ↦ (hbound t).trans_eq ?_⟩⟩
  swap
  · have h1 := norm_exp_line c 0 t
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h1
    rw [reals_exp, h1]
  -- the double integral
  have hsre : ∀ y : ℝ, ((c + y * I : ℂ) - s).re < 0 := fun y ↦ by
    rw [Complex.sub_re, re_add]; linarith
  have hprod : Integrable (Function.uncurry fun (y t : ℝ) ↦
      F (c + y * I) * Complex.exp (((c + y * I : ℂ) - s) * t))
      (volume.prod (volume.restrict (Ioi 0))) := by
    have h1 : Integrable (fun t : ℝ ↦ Real.exp ((c - s.re) * t)) (volume.restrict (Ioi 0)) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine (hFi.norm.mul_prod h1).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · exact (hFi.1.comp_fst).mul (Continuous.aestronglyMeasurable (by fun_prop))
    · rw [Function.uncurry, norm_mul, Complex.norm_exp]
      refine le_of_eq ?_
      congr 2
      simp
  have hf : ∀ t : ℝ, bromwichLine c F t * laplaceKernel reals s t =
      (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, F (c + y * I) * Complex.exp (((c + y * I : ℂ) - s) * t) :=
    fun t ↦ by
      rw [bromwichLine, reals_kernel, mul_assoc, ← integral_mul_const]
      congr 2
      ext y
      rw [reals_exp, sub_mul, sub_eq_add_neg, Complex.exp_add, neg_mul]; ring
  have hconv : ConvergesAbs reals (bromwichLine c F) s := by
    rw [ConvergesAbs, deltaMeasure_reals, integrableOn_Ici_iff_integrableOn_Ioi]
    simp only [hf]
    exact (hprod.integral_prod_right).const_mul _
  refine ⟨hconv, isRegressive_const_iff reals s |>.2 fun t _ ↦ by rw [mu_reals]; simp, ?_⟩
  have hval : ∫ t in Ici 0, bromwichLine c F t * laplaceKernel reals s t ∂reals.deltaMeasure =
      F s := by
    rw [deltaMeasure_reals, integral_Ici_eq_integral_Ioi]
    simp only [hf]
    rw [integral_const_mul, ← integral_integral_swap hprod]
    have h1 : ∀ y : ℝ, ∫ t in Ioi (0 : ℝ), F (c + y * I) *
        Complex.exp (((c + y * I : ℂ) - s) * t) = F (c + y * I) / (s - (c + y * I)) := fun y ↦ by
      rw [integral_const_mul, integral_exp_mul_complex_Ioi (hsre y), Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, ← neg_sub s, neg_div_neg_eq, mul_one_div]
    have h2 : Integrable fun y : ℝ ↦ F (c + y * I) / (s - (c + y * I)) := by
      have := hprod.integral_prod_left
      exact this.congr (ae_of_all _ h1)
    simp only [h1]
    rw [cauchy_line hF hF0 hs h2, ← mul_assoc, inv_mul_cancel₀ (by
      have := Real.pi_ne_zero; exact mul_ne_zero two_ne_zero (by exact_mod_cast this)), one_mul]
  rw [← hval]
  exact tendsto_deltaIntegral forward_reals hconv

end ErgodicLaplace
