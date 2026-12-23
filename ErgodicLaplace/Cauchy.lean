/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.SqrtAnalytic
import ErgodicLaplace.Green

/-!
# Cauchy's theorem for the contour of Section 5

Let `Y ≥ 0` be continuous and locally the square root of an analytic function, with `Y = 0` far to
the right. The contour consists of the graphs of `-Y` (from left to right) and of `Y` (from right to
left). Where `Y = 0` the two parts cancel. So this contour runs once around each component of the
set `|y| < Y(x)`, with this set on its left. The number of components does not matter, so the
proof covers both cases of Theorem 5.2: "simply connected" and "multiply connected".

## Main definitions

* `curveFun Y h`: the integrand of `∮ h dz`, with parameter `x = Re z`.
* `IsContour Y`: the assumptions on `Y`.

## Main statements

* `integral_outer`, `integral_inner`: Cauchy's theorem outside and inside of the contour.
* `integral_rect_inv`: the winding number of a rectangle.
-/

open Set Filter Topology MeasureTheory Metric

open Complex (I)

namespace ErgodicLaplace

/-- The integrand of `∮ h dz` over the graphs of `-Y` (to the right) and of `Y` (to the left). -/
noncomputable def curveFun (Y : ℝ → ℝ) (h : ℂ → ℂ) (x : ℝ) : ℂ :=
  h (x + (-Y x : ℝ) * I) * (1 + (-deriv Y x : ℝ) * I) - h (x + Y x * I) * (1 + deriv Y x * I)

/-- The assumptions on the contour. -/
structure IsContour (Y : ℝ → ℝ) : Prop where
  sqrtAnalytic : ∀ x, SqrtAnalyticAt Y x
  nonneg : ∀ x, 0 ≤ Y x
  right : ∃ c, ∀ x ≥ c, Y x = 0

variable {Y : ℝ → ℝ} {h : ℂ → ℂ} {a b H : ℝ}

theorem IsContour.continuous (hY : IsContour Y) : Continuous Y :=
  SqrtAnalyticAt.continuous hY.sqrtAnalytic

theorem curveFun_eq_zero {x : ℝ} (hx : Y =ᶠ[𝓝 x] fun _ ↦ 0) (h : ℂ → ℂ) : curveFun Y h x = 0 := by
  have h1 : Y x = 0 := hx.eq_of_nhds
  have h2 : deriv Y x = 0 := by rw [hx.deriv_eq, deriv_const]
  simp [curveFun, h1, h2]

/-- Local integrability of the integrand. -/
theorem integrableAtFilter_curveFun (hY : IsContour Y) {x : ℝ}
    (hx : (AnalyticAt ℂ h (x + (-Y x : ℝ) * I) ∧ AnalyticAt ℂ h (x + Y x * I)) ∨
      Y =ᶠ[𝓝 x] fun _ ↦ 0) : IntegrableAtFilter (curveFun Y h) (𝓝 x) := by
  rcases hx with ⟨h1, h2⟩ | hx
  · have hYc := hY.continuous
    have hd : IntegrableAtFilter (deriv Y) (𝓝 x) :=
      SqrtAnalyticAt.integrableAtFilter hY.sqrtAnalytic x
    have key : ∀ W : ℝ → ℝ, Continuous W → IntegrableAtFilter (deriv W) (𝓝 x) →
        AnalyticAt ℂ h (x + W x * I) →
        IntegrableAtFilter (fun x : ℝ ↦ h (x + W x * I) * (1 + deriv W x * I)) (𝓝 x) := by
      intro W hW hW' han
      have hg : ContinuousAt (fun x : ℝ ↦ (x + W x * I : ℂ)) x := by fun_prop
      have hc : ∀ᶠ u in 𝓝 x, ContinuousAt (fun x : ℝ ↦ h (x + W x * I)) u := by
        filter_upwards [hg.eventually han.eventually_analyticAt] with u hu
        exact hu.continuousAt.comp (f := fun x : ℝ ↦ (x + W x * I : ℂ)) (by fun_prop)
      obtain ⟨s, hs, hs'⟩ := hW'
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (inter_mem hs hc)
      refine ⟨closedBall x (ε / 2), closedBall_mem_nhds x (by positivity), ?_⟩
      have hsub : closedBall x (ε / 2) ⊆ ball x ε := closedBall_subset_ball (by linarith)
      have hcont : ContinuousOn (fun x : ℝ ↦ h (x + W x * I)) (closedBall x (ε / 2)) :=
        fun u hu ↦ (hεs (hsub hu)).2.continuousWithinAt
      have h3 : IntegrableOn (fun x : ℝ ↦ (1 + deriv W x * I : ℂ)) (closedBall x (ε / 2)) := by
        refine (continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)).add
          (Integrable.mul_const ?_ I)
        exact (hs'.mono_set fun u hu ↦ (hεs (hsub hu)).1).ofReal
      exact h3.continuousOn_mul hcont (isCompact_closedBall _ _)
    have hneg : deriv (fun x ↦ -Y x) = fun x ↦ -deriv Y x := by
      ext u; exact deriv.fun_neg
    have k1 := key (fun x ↦ -Y x) hYc.neg (by rw [hneg]; exact hd.neg) h1
    have k2 := key Y hYc hd h2
    rw [hneg] at k1
    exact k1.sub k2
  · obtain ⟨s, hs, hs'⟩ := (eventually_eventually_nhds.2 hx).exists_mem
    refine ⟨interior s, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hs), ?_⟩
    exact (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℂ)) (interior s)).congr_fun
      (fun u hu ↦ (curveFun_eq_zero (hs' u (interior_subset hu)) h).symm)
      isOpen_interior.measurableSet

theorem intervalIntegrable_curveFun (hY : IsContour Y) (hab : a ≤ b)
    (hx : ∀ x ∈ Icc a b, (AnalyticAt ℂ h (x + (-Y x : ℝ) * I) ∧ AnalyticAt ℂ h (x + Y x * I)) ∨
      Y =ᶠ[𝓝 x] fun _ ↦ 0) : IntervalIntegrable (curveFun Y h) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab (by simp)]
  exact LocallyIntegrableOn.integrableOn_isCompact (fun x hx' ↦
    (integrableAtFilter_curveFun hY (hx x hx')).filter_mono nhdsWithin_le_nhds) isCompact_Icc

/-- **Cauchy's theorem outside of the contour.** -/
theorem integral_outer (hY : IsContour Y) (hab : a ≤ b) (hH : ∀ x ∈ Icc a b, Y x ≤ H)
    (hh : ∀ x ∈ Icc a b, ∀ y : ℝ, Y x ≤ |y| → AnalyticAt ℂ h (x + y * I)) :
    ∫ x in a..b, curveFun Y h x =
      (∫ x in a..b, h (x + (-H : ℝ) * I)) - (∫ x in a..b, h (x + H * I)) +
      ((slab h Y (fun _ ↦ H) b + slab h (fun _ ↦ -H) (fun x ↦ -Y x) b) -
        (slab h Y (fun _ ↦ H) a + slab h (fun _ ↦ -H) (fun x ↦ -Y x) a)) := by
  have hYc := hY.continuous
  have hN : Continuous fun x ↦ -Y x := hYc.neg
  have hup : ∀ x ∈ Icc a b, ∀ y ∈ Icc (Y x) H, AnalyticAt ℂ h (x + y * I) := fun x hx y hy ↦
    hh x hx y (hy.1.trans (le_abs_self y))
  have hdn : ∀ x ∈ Icc a b, ∀ y ∈ Icc (-H) (-Y x), AnalyticAt ℂ h (x + y * I) := fun x hx y hy ↦
    hh x hx y ((le_neg.1 hy.2).trans (neg_le_abs y))
  have hHc : ∀ K : ℝ, |K| = H → ContinuousOn (fun x : ℝ ↦ h (x + K * I)) (Icc a b) :=
    fun K hK x hx ↦ ((hh x hx K (by rw [hK]; exact hH x hx)).continuousAt.comp
      (f := fun x : ℝ ↦ (x + K * I : ℂ)) (by fun_prop)).continuousWithinAt
  have hH0 : 0 ≤ H := (hY.nonneg a).trans (hH a ⟨le_rfl, hab⟩)
  have i1 : IntervalIntegrable (fun x : ℝ ↦ h (x + H * I)) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hHc H (abs_of_nonneg hH0))
  have i2 : IntervalIntegrable (fun x : ℝ ↦ h (x + (-H : ℝ) * I)) volume a b :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hab]; exact hHc (-H) (by rw [abs_neg, abs_of_nonneg hH0]))
  have i3 : IntervalIntegrable (curveFun Y h) volume a b :=
    intervalIntegrable_curveFun hY hab fun x hx ↦ Or.inl
      ⟨hh x hx _ (by rw [abs_neg, abs_of_nonneg (hY.nonneg x)]),
        hh x hx _ (by rw [abs_of_nonneg (hY.nonneg x)])⟩
  have key := integral_eq_of_hasDerivAt_off_countable_of_le
    (slab h Y (fun _ ↦ H) + slab h (fun _ ↦ -H) (fun x ↦ -Y x))
    (fun x ↦ curveFun Y h x + h (x + H * I) - h (x + (-H : ℝ) * I)) hab
    (SqrtAnalyticAt.countable hY.sqrtAnalytic) (fun x hx ↦ ?_) (fun x hx ↦ ?_) ((i3.add i1).sub i2)
  · rw [intervalIntegral.integral_sub (i3.add i1) i2, intervalIntegral.integral_add i3 i1] at key
    simp only [Pi.add_apply] at key
    linear_combination key
  · have c1 := continuousAt_slab (h := h) (W₁ := Y) (W₂ := fun _ ↦ H) (hH x hx) (hup x hx)
      hYc.continuousAt continuousAt_const
    have c2 := continuousAt_slab (h := h) (W₁ := fun _ ↦ -H) (W₂ := fun x ↦ -Y x)
      (neg_le_neg (hH x hx)) (hdn x hx) continuousAt_const hN.continuousAt
    exact (c1.add c2).continuousWithinAt
  · have hx' := Ioo_subset_Icc_self hx.1
    have hd : HasDerivAt Y (deriv Y x) x := (not_not.1 hx.2).hasDerivAt
    have hd' : HasDerivAt (fun x ↦ -Y x) (-deriv Y x) x := hd.neg
    have c1 := hasDerivAt_slab (h := h) (W₁ := Y) (W₂ := fun _ ↦ H) (hH x hx') (hup x hx') hd
      (hasDerivAt_const x H)
    have c2 := hasDerivAt_slab (h := h) (W₁ := fun _ ↦ -H) (W₂ := fun x ↦ -Y x)
      (neg_le_neg (hH x hx')) (hdn x hx') (hasDerivAt_const x (-H)) hd'
    convert c1.add c2 using 1
    simp only [curveFun, Complex.ofReal_zero, zero_mul, add_zero, mul_one]
    ring

/-- **Cauchy's theorem inside of the contour.** -/
theorem integral_inner (hY : IsContour Y) (hab : a ≤ b)
    (hh : ∀ x ∈ Icc a b, (∀ y : ℝ, |y| ≤ Y x → AnalyticAt ℂ h (x + y * I)) ∨
      Y =ᶠ[𝓝 x] fun _ ↦ 0) :
    ∫ x in a..b, curveFun Y h x = slab h (fun x ↦ -Y x) Y a - slab h (fun x ↦ -Y x) Y b := by
  have hYc := hY.continuous
  have hN : Continuous fun x ↦ -Y x := hYc.neg
  have hle : ∀ x, -Y x ≤ Y x := fun x ↦ by linarith [hY.nonneg x]
  have hzero : ∀ x, (Y =ᶠ[𝓝 x] fun _ ↦ 0) → slab h (fun x ↦ -Y x) Y =ᶠ[𝓝 x] fun _ ↦ 0 :=
    fun x hx ↦ hx.mono fun u hu ↦ by simp [slab, hu]
  have i3 : IntervalIntegrable (curveFun Y h) volume a b :=
    intervalIntegrable_curveFun hY hab fun x hx ↦ (hh x hx).imp_left fun h1 ↦
      ⟨h1 _ (by rw [abs_neg, abs_of_nonneg (hY.nonneg x)]), h1 _ (abs_of_nonneg (hY.nonneg x)).le⟩
  have key := integral_eq_of_hasDerivAt_off_countable_of_le (slab h (fun x ↦ -Y x) Y)
    (fun x ↦ -curveFun Y h x) hab (SqrtAnalyticAt.countable hY.sqrtAnalytic) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) i3.neg
  · rw [intervalIntegral.integral_neg] at key
    linear_combination -key
  · rcases hh x hx with h1 | h1
    · exact (continuousAt_slab (W₁ := fun x ↦ -Y x) (W₂ := Y) (hle x)
        (fun y hy ↦ h1 y (abs_le.2 hy)) hN.continuousAt hYc.continuousAt).continuousWithinAt
    · exact (continuousAt_const.congr (hzero x h1).symm).continuousWithinAt
  · rcases hh x (Ioo_subset_Icc_self hx.1) with h1 | h1
    · have hd : HasDerivAt Y (deriv Y x) x := (not_not.1 hx.2).hasDerivAt
      have hd' : HasDerivAt (fun x ↦ -Y x) (-deriv Y x) x := hd.neg
      convert hasDerivAt_slab (W₁ := fun x ↦ -Y x) (W₂ := Y) (hle x)
        (fun y hy ↦ h1 y (abs_le.2 hy)) hd' hd using 1
      simp only [curveFun]; ring
    · rw [curveFun_eq_zero h1, neg_zero]
      exact (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq (hzero x h1)

/-! ### The winding number of a rectangle -/

theorem log_quarter {v : ℂ} (h1 : 0 < v.re) (h2 : 0 < v.im) :
    Complex.log v - Complex.log (-I * v) = Real.pi / 2 * I := by
  have hv : v ≠ 0 := fun h ↦ by simp [h] at h1
  have h3 : 0 < v.arg := by
    rcases (Complex.arg_nonneg_iff.2 h2.le).eq_or_lt with h | h
    · exact absurd (Complex.arg_eq_zero_iff.1 h.symm).2 h2.ne'
    · exact h
  have h4 : v.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.2 (Or.inl h1)
  rw [(Complex.log_mul_eq_add_log_iff (neg_ne_zero.2 Complex.I_ne_zero) hv).2 ?_,
    Complex.log_neg_I]
  · ring
  · rw [Complex.arg_neg_I]
    constructor <;> linarith [Real.pi_pos]

theorem integral_log {u v : ℝ} (w e g : ℂ) (hg : g ≠ 0)
    (h : ∀ t ∈ uIcc u v, 0 < (g * (w + t * e)).re) :
    ∫ t in u..v, e / (w + t * e) =
      Complex.log (g * (w + v * e)) - Complex.log (g * (w + u * e)) := by
  have hne : ∀ t ∈ uIcc u v, w + (t : ℂ) * e ≠ 0 := fun t ht h0 ↦ by
    have := h t ht; simp [h0] at this
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ Complex.log (g * (w + t * e))) (fun t ht ↦ ?_)
    (ContinuousOn.intervalIntegrable ?_)
  · have h1 : HasDerivAt (fun t : ℝ ↦ g * (w + t * e)) (g * (1 * e)) t :=
      ((((Complex.ofRealCLM.hasDerivAt (x := t))).mul_const e).const_add w).const_mul g
    convert h1.clog_real (Or.inl (h t ht)) using 1
    have := hne t ht
    field_simp
  · have hc : ContinuousOn (fun t : ℝ ↦ (w + t * e : ℂ)) (uIcc u v) := by fun_prop
    have h5 : ContinuousOn (fun t : ℝ ↦ e / (w + t * e)) (uIcc u v) := by
      fun_prop (disch := assumption)
    exact h5

/-- **The winding number of a rectangle** around an interior point. -/
theorem integral_rect_inv {s : ℂ} (ha : a < s.re) (hb : s.re < b) (hH : |s.im| < H) :
    (∫ x in a..b, (1 : ℂ) / ((x + (-H : ℝ) * I) - s)) - (∫ x in a..b, (1 : ℂ) / ((x + H * I) - s)) +
      (I * ∫ t in (-H)..H, (1 : ℂ) / ((b + t * I) - s)) -
      (I * ∫ t in (-H)..H, (1 : ℂ) / ((a + t * I) - s)) = 2 * Real.pi * I := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hH
  have e1 : ∫ x in a..b, (1 : ℂ) / ((x + (-H : ℝ) * I) - s) =
      Complex.log (I * ((b + (-H : ℝ) * I) - s)) - Complex.log (I * ((a + (-H : ℝ) * I) - s)) := by
    have := integral_log (u := a) (v := b) ((-H : ℝ) * I - s) 1 I Complex.I_ne_zero
      fun t _ ↦ by simp; linarith
    convert this using 3 <;> ring_nf
  have e2 : ∫ x in a..b, (1 : ℂ) / ((x + H * I) - s) =
      Complex.log (-I * ((b + H * I) - s)) - Complex.log (-I * ((a + H * I) - s)) := by
    have := integral_log (u := a) (v := b) (H * I - s) 1 (-I) (neg_ne_zero.2 Complex.I_ne_zero)
      fun t _ ↦ by simp; linarith
    convert this using 3 <;> ring_nf
  have e3 : I * ∫ t in (-H)..H, (1 : ℂ) / ((b + t * I) - s) =
      Complex.log ((b + H * I) - s) - Complex.log ((b + (-H : ℝ) * I) - s) := by
    have := integral_log (u := -H) (v := H) (b - s) I 1 one_ne_zero fun t _ ↦ by simp; linarith
    rw [← intervalIntegral.integral_const_mul]
    convert this using 3 <;> ring_nf
  have e4 : I * ∫ t in (-H)..H, (1 : ℂ) / ((a + t * I) - s) =
      Complex.log (-((a + H * I) - s)) - Complex.log (-((a + (-H : ℝ) * I) - s)) := by
    have := integral_log (u := -H) (v := H) (a - s) I (-1) (by norm_num)
      fun t _ ↦ by simp; linarith
    rw [← intervalIntegral.integral_const_mul]
    convert this using 3 <;> ring_nf
  have q1 := log_quarter (v := I * ((b + (-H : ℝ) * I) - s)) (by simp; linarith) (by simp; linarith)
  have q2 := log_quarter (v := (b + H * I) - s) (by simp; linarith) (by simp; linarith)
  have q3 := log_quarter (v := -I * ((a + H * I) - s)) (by simp; linarith) (by simp; linarith)
  have q4 := log_quarter (v := -((a + (-H : ℝ) * I) - s)) (by simp; linarith) (by simp; linarith)
  have s1 : ∀ w : ℂ, -I * (I * w) = w := fun w ↦ by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I]; ring
  have s3 : ∀ w : ℂ, -I * (-I * w) = -w := fun w ↦ by
    linear_combination w * Complex.I_mul_I
  have s4 : ∀ w : ℂ, -I * -w = I * w := fun w ↦ by ring
  rw [s1] at q1
  rw [s3] at q3
  rw [s4] at q4
  rw [e1, e2, e3, e4]
  linear_combination q1 + q2 + q3 + q4

end ErgodicLaplace
