/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.CounterexampleValue
import ErgodicLaplace.InversionTheorem

/-!
# Section 5: why Lemma 5.1 and Theorem 5.2 need a change

Let `TJ = {0, 1} ∪ [2, 3] ∪ {4} ∪ …` and `F(z) = 1/z²`. For every `c > 0`, `F` satisfies all
conditions of Theorem 5.2 as printed: it is holomorphic, bounded, tends to `0`, and is absolutely
integrable over the curve `Re_m(z) = c`. But the Bromwich integral (5.2), as a limit of integrals
over bounded parts of the curve, has the value `1/2` at `t = 1`, while a function with the transform
`F` has the value `1`. As `1` is an isolated point, this changes the transform.

## Main statements

* `lemma_5_1_counterexample`: `e_z(1, 0) = 1 + z` is not bounded on the curve.
* `theorem_5_2_counterexample`: the statement above.
-/

open Set Filter Topology MeasureTheory

open Complex (I)

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW
open BPCh3 (IsT0 HasLaplace laplaceKernel)

/-- The curve `Re_m(z) = c` for `TJ`. -/
noncomputable def curveJ (c : ℝ) : ℝ → ℝ := contour grainJ (fun k ↦ (countJ k : ℝ)) c

/-- `F(z) = 1/z²`. -/
noncomputable def FJ (z : ℂ) : ℂ := 1 / z ^ 2

instance : Nonempty (Scattered grainJ) := ⟨⟨0, rfl⟩⟩

/-- The level of the curve. -/
noncomputable def levelJ (c : ℝ) : ℝ := Real.exp c * (1 + c) ^ 2

variable {c : ℝ}

theorem growthJ_real (hc : 0 ≤ c) :
    growth grainJ (fun k ↦ (countJ k : ℝ)) (c : ℂ) = levelJ c := by
  rw [growthJ, Complex.ofReal_re, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), levelJ]

theorem growthJ_add (x y : ℝ) : growth grainJ (fun k ↦ (countJ k : ℝ)) (x + y * I) =
    Real.exp x * ((1 + x) ^ 2 + y ^ 2) := by
  rw [growthJ, re_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp; ring

theorem one_lt_levelJ (hc : 0 < c) : 1 < levelJ c := by
  have h1 := Real.add_one_lt_exp hc.ne'
  unfold levelJ
  nlinarith [sq_nonneg c, Real.exp_pos c]

theorem levelJ_exp_pos (hc : 0 < c) (x : ℝ) : 0 < levelJ c * Real.exp (-x) :=
  mul_pos (one_pos.trans (one_lt_levelJ hc)) (Real.exp_pos (-x))

theorem isContour_curveJ (hc : 0 < c) : IsContour (curveJ c) :=
  isContour_contour grainJ_pos countJ_pos' hc.le

/-- Points of the closed region are not `0`. -/
theorem ne_zero_of_growth (hc : 0 < c) {z : ℂ}
    (hz : growth grainJ (fun k ↦ (countJ k : ℝ)) c ≤ growth grainJ (fun k ↦ (countJ k : ℝ)) z) :
    z ≠ 0 := by
  rintro rfl
  rw [growthJ_real hc.le, growthJ] at hz
  simp only [Complex.zero_re, Real.exp_zero, add_zero, norm_one] at hz
  linarith [one_lt_levelJ hc]

theorem analyticAt_FJ {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ FJ z := by
  have h : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2) z := by fun_prop
  exact AnalyticAt.div (f := fun _ : ℂ ↦ (1 : ℂ)) (g := fun z : ℂ ↦ z ^ 2) analyticAt_const h
    (pow_ne_zero 2 hz)

theorem norm_FJ (z : ℂ) : ‖FJ z‖ = 1 / ‖z‖ ^ 2 := by
  rw [FJ, norm_div, norm_one, norm_pow]

theorem admissible_FJ (hc : 0 < c) : Admissible grainJ (fun k ↦ (countJ k : ℝ)) c FJ where
  analytic z hz := analyticAt_FJ (ne_zero_of_growth hc hz)
  vanishes ε hε := by
    refine ⟨max 1 (1 / ε), fun z _ hz ↦ ?_⟩
    have h1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have h2 : 1 / ε ≤ ‖z‖ := (le_max_right _ _).trans hz
    rw [div_le_iff₀ hε] at h2
    rw [norm_FJ, div_le_iff₀ (by positivity)]
    nlinarith

theorem bounded_FJ (hc : 0 < c) : ∃ M, ∀ z : ℂ,
    growth grainJ (fun k ↦ (countJ k : ℝ)) c ≤ growth grainJ (fun k ↦ (countJ k : ℝ)) z →
      ‖FJ z‖ ≤ M := by
  -- `|z| ≥ r` as soon as `e^r (1 + r)² ≤ e^c (1 + c)²`, and `r = c` will do
  refine ⟨1 / c ^ 2, fun z hz ↦ ?_⟩
  have h1 : c ≤ ‖z‖ := by
    by_contra! h
    rw [growthJ_real hc.le, growthJ] at hz
    have h2 := Real.exp_lt_exp.2 ((Complex.re_le_norm z).trans_lt h)
    have h3 : ‖1 + z‖ ≤ 1 + c := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have h4 : ‖1 + z‖ ^ 2 ≤ (1 + c) ^ 2 := by gcongr
    unfold levelJ at hz
    have h5 : 0 < (1 + c) ^ 2 := by positivity
    nlinarith [Real.exp_pos z.re, Real.exp_pos c,
      mul_le_mul_of_nonneg_left h4 (Real.exp_pos z.re).le]
  rw [norm_FJ]
  gcongr

/-! ### The curve far to the left -/

theorem curveJ_eq (hc : 0 < c) {x y : ℝ} (hy : 0 ≤ y)
    (h : Real.exp x * ((1 + x) ^ 2 + y ^ 2) = levelJ c) : curveJ c x = y := by
  refine height_eq (m := fun k : Scattered grainJ ↦ (grainJ k).1)
    (d := fun k : Scattered grainJ ↦ (countJ k : ℝ)) (fun k ↦ grainJ_pos k)
    (fun k ↦ countJ_pos' k) (intervalRate_nonneg grainJ_pos countJ_pos') hy ?_
  have h1 := growth_sq grainJ (fun k ↦ (countJ k : ℝ)) (x + y * I)
  have h2 := growth_sq grainJ (fun k ↦ (countJ k : ℝ)) (c : ℂ)
  rw [re_add, im_add] at h1
  rw [Complex.ofReal_re, Complex.ofReal_im] at h2
  rw [← h1, ← h2, growthJ_add, h, growthJ_real hc.le]

theorem curveJ_formula (hc : 0 < c) {x : ℝ} (h : (1 + x) ^ 2 ≤ levelJ c * Real.exp (-x)) :
    curveJ c x = √(levelJ c * Real.exp (-x) - (1 + x) ^ 2) := by
  refine curveJ_eq hc (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (by linarith), add_sub_cancel, mul_left_comm, ← Real.exp_add]
  simp

theorem exp_large {x : ℝ} (hx : x ≤ -12) : x ^ 4 / 64 ≤ Real.exp (-x) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := -x / 2) (by linarith)
  have h2 : Real.exp (-x) = Real.exp (-x / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2]
  have h3 : x ^ 2 / 8 ≤ Real.exp (-x / 2) := by nlinarith
  calc x ^ 4 / 64 = (x ^ 2 / 8) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- `Y(x)² ≥ K e^{-x} / 2` for `x ≤ -12`. -/
theorem curveJ_left (hc : 0 < c) {x : ℝ} (hx : x ≤ -12) :
    (1 + x) ^ 2 ≤ levelJ c * Real.exp (-x) / 2 := by
  have h1 := exp_large hx
  have h2 := one_lt_levelJ hc
  have h3 := Real.exp_pos (-x)
  have h4 : (1 + x) ^ 2 ≤ x ^ 2 := by nlinarith
  have h6 : 0 ≤ x ^ 2 - 128 := by nlinarith
  have h5 : x ^ 2 ≤ x ^ 4 / 128 := by nlinarith [mul_nonneg (sq_nonneg x) h6]
  nlinarith

theorem curveJ_sq (hc : 0 < c) {x : ℝ} (hx : x ≤ -12) :
    curveJ c x ^ 2 = levelJ c * Real.exp (-x) - (1 + x) ^ 2 ∧
      levelJ c * Real.exp (-x) / 2 ≤ curveJ c x ^ 2 := by
  have h1 := curveJ_left hc hx
  have h2 := mul_pos (one_pos.trans (one_lt_levelJ hc)) (Real.exp_pos (-x))
  have h3 : curveJ c x ^ 2 = levelJ c * Real.exp (-x) - (1 + x) ^ 2 := by
    rw [curveJ_formula hc (by linarith), Real.sq_sqrt (by linarith)]
  exact ⟨h3, by linarith⟩

/-- `Y(x) ≥ x²/12` for `x ≤ -12`. -/
theorem curveJ_large (hc : 0 < c) {x : ℝ} (hx : x ≤ -12) : x ^ 2 / 12 ≤ curveJ c x := by
  have h1 := (curveJ_sq hc hx).2
  have h2 := exp_large hx
  have h3 := one_lt_levelJ hc
  have h4 := Real.exp_pos (-x)
  refine abs_le_of_sq_le_sq' ?_ ((isContour_curveJ hc).nonneg x) |>.2
  nlinarith [sq_nonneg (x ^ 2)]

/-- `Y(x) ≥ e^{-x/2}/2` for `x ≤ -12`. -/
theorem curveJ_large' (hc : 0 < c) {x : ℝ} (hx : x ≤ -12) :
    Real.exp (-x / 2) / 2 ≤ curveJ c x := by
  have h1 := (curveJ_sq hc hx).2
  have h2 : Real.exp (-x) = Real.exp (-x / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 := one_lt_levelJ hc
  refine abs_le_of_sq_le_sq' ?_ ((isContour_curveJ hc).nonneg x) |>.2
  rw [h2] at h1
  nlinarith [sq_nonneg (Real.exp (-x / 2))]

theorem growth_curveJ (hc : 0 < c) {x : ℝ} (hx : x ≤ -12) :
    growth grainJ (fun k ↦ (countJ k : ℝ)) (x + curveJ c x * I) =
      growth grainJ (fun k ↦ (countJ k : ℝ)) c := by
  rw [growthJ_add, (curveJ_sq hc hx).1, growthJ_real hc.le, add_sub_cancel, mul_left_comm,
    ← Real.exp_add]
  simp

/-- **Lemma 5.1 is not correct for all time scales**: `|e_z(1, 0)|` is not bounded on the curve. -/
theorem lemma_5_1_counterexample (hc : 0 < c) (C : ℝ) : ∃ z : ℂ,
    growth grainJ (fun k ↦ (countJ k : ℝ)) z = growth grainJ (fun k ↦ (countJ k : ℝ)) c ∧
      TJ.T.IsRegressive (fun _ ↦ z) ∧ C < ‖TJ.T.deltaExp (fun _ ↦ z) 1 0‖ := by
  set x := -12 - |C|
  have hx : x ≤ -12 := by have := abs_nonneg C; simp only [x]; linarith
  have h1 := curveJ_large hc hx
  have h2 : |C| < curveJ c x := by
    have h3 := abs_nonneg C
    have h4 : |C| * 12 < x ^ 2 := by simp only [x]; nlinarith
    linarith
  have hreg : TJ.T.IsRegressive (fun _ ↦ (x + curveJ c x * I : ℂ)) :=
    isRegressive_of_im_ne_zero (by rw [im_add]; exact ((abs_nonneg C).trans_lt h2).ne')
  refine ⟨x + curveJ c x * I, growth_curveJ hc hx, hreg, ?_⟩
  rw [TJ_exp1 hreg]
  have h5 := Complex.abs_im_le_norm (1 + (x + curveJ c x * I : ℂ))
  rw [Complex.add_im, im_add, Complex.one_im, zero_add] at h5
  exact (le_abs_self C).trans_lt (h2.trans_le ((le_abs_self _).trans h5))

/-! ### `F` is absolutely integrable on the curve -/

theorem hasDerivAt_curveJ (hc : 0 < c) {x : ℝ} (hx : x < -12) : HasDerivAt (curveJ c)
    ((-(levelJ c * Real.exp (-x)) - 2 * (1 + x)) / (2 * curveJ c x)) x := by
  have hs := curveJ_sq hc hx.le
  have hpos : 0 < curveJ c x := by
    have := curveJ_large' hc hx.le; have := Real.exp_pos (-x / 2); linarith
  have h1 : HasDerivAt (fun x ↦ levelJ c * Real.exp (-x) - (1 + x) ^ 2)
      (-(levelJ c * Real.exp (-x)) - 2 * (1 + x)) x := by
    have a1 := ((hasDerivAt_neg x).exp).const_mul (levelJ c)
    have a2 := ((hasDerivAt_id x).const_add 1).pow 2
    refine (a1.sub a2).congr_deriv ?_
    simp
  have h2 := h1.sqrt (by rw [← hs.1]; positivity)
  rw [← curveJ_formula hc (by linarith [curveJ_left hc hx.le, levelJ_exp_pos hc x])] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with u hu
  exact curveJ_formula hc (by linarith [curveJ_left hc (le_of_lt hu), levelJ_exp_pos hc u])

theorem curveNorm_le (hc : 0 < c) {x : ℝ} (hx : x < -12) :
    curveNorm (curveJ c) FJ x ≤ 8 * Real.exp (1 / 2 * x) := by
  obtain ⟨h1, h2⟩ := curveJ_sq hc hx.le
  have h3 := curveJ_large' hc hx.le
  have h4 := curveJ_large hc hx.le
  have hE := Real.exp_pos (-x / 2)
  have hY1 : 1 ≤ curveJ c x := by nlinarith
  have hY0 : 0 < curveJ c x := by linarith
  set E := levelJ c * Real.exp (-x)
  set Y := curveJ c x
  have hd : |deriv (curveJ c) x| ≤ Y := by
    rw [(hasDerivAt_curveJ hc hx).deriv, abs_div, abs_of_pos (show 0 < 2 * Y by linarith),
      div_le_iff₀ (by linarith)]
    have h5 := curveJ_left hc hx.le
    rw [abs_le]
    constructor <;> nlinarith
  have hn : ∀ y : ℝ, |y| = Y → ‖FJ (x + y * I)‖ ≤ 1 / Y ^ 2 := fun y hy ↦ by
    rw [FJ, norm_div, norm_one, norm_pow]
    have := Complex.abs_im_le_norm (x + y * I : ℂ)
    rw [im_add, hy] at this
    gcongr
  have n1 := hn (-Y) (by rw [abs_neg, abs_of_pos hY0])
  have n2 := hn Y (abs_of_pos hY0)
  calc curveNorm (curveJ c) FJ x ≤ (1 / Y ^ 2 + 1 / Y ^ 2) * (1 + Y) := by
        unfold curveNorm; gcongr
    _ ≤ (1 / Y ^ 2 + 1 / Y ^ 2) * (Y + Y) := by gcongr
    _ = 4 / Y := by field_simp; ring
    _ ≤ 4 / (Real.exp (-x / 2) / 2) := by gcongr
    _ = 8 * Real.exp (1 / 2 * x) := by
      rw [show 1 / 2 * x = -(-x / 2) by ring, Real.exp_neg]; field_simp; ring

theorem integrable_FJ (hc : 0 < c) :
    WeightedIntegrable grainJ (fun k ↦ (countJ k : ℝ)) c 0 FJ := by
  have hY := isContour_curveJ hc
  have hO : Outside (curveJ c) FJ := outside_contour grainJ_pos countJ_pos' (admissible_FJ hc)
  unfold WeightedIntegrable
  simp only [pow_zero, one_mul]
  have h1 := integrableOn_weight hY hO 0 (-13) c
  simp only [pow_zero, one_mul] at h1
  have h2 : IntegrableOn (curveNorm (curveJ c) FJ) (Iic (-13)) := by
    have hYc := hY.continuous
    have c1 := continuous_comp_curve hO hYc.neg fun x ↦ by
      rw [Pi.neg_apply, abs_neg, abs_of_nonneg (hY.nonneg x)]
    have c2 := continuous_comp_curve hO hYc fun x ↦ (abs_of_nonneg (hY.nonneg x)).ge
    have hm : Measurable (curveNorm (curveJ c) FJ) :=
      (c1.norm.add c2.norm).measurable.mul (measurable_const.add (measurable_deriv _).abs)
    refine Integrable.mono'
      ((integrableOn_exp_mul_Iic (a := 1 / 2) (by norm_num) (-13)).const_mul 8)
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hx : x ≤ -13 := hx
    have : 0 ≤ curveNorm (curveJ c) FJ x := by unfold curveNorm; positivity
    rw [Real.norm_of_nonneg this]
    exact curveNorm_le hc (by linarith)
  refine (h2.union h1).mono_set fun x hx ↦ ?_
  have h3 := growth_eq_of_supp grainJ_pos countJ_pos' hx (abs_of_nonneg (hY.nonneg x))
  have h4 := re_le_of_growth_le grainJ_pos countJ_pos' hc.le h3.le
  rw [re_add] at h4
  rcases le_total x (-13) with h | h
  · exact Or.inl h
  · right; rw [uIcc_of_le (by linarith)]; exact ⟨h, h4⟩

/-! ### The Bromwich integral at `t = 1` -/

theorem mem_slitPlane_of_curveJ (hc : 0 < c) {x y : ℝ} (hy : |y| = curveJ c x) :
    (x + y * I : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, re_add, im_add]
  by_contra! h
  obtain ⟨hx, rfl⟩ := h
  have h1 := growth_le_of_outside grainJ_pos countJ_pos' (c := c) (x := x) (y := 0) hy.ge
  rw [growthJ_real hc.le, growthJ_add] at h1
  have h2 := one_lt_levelJ hc
  -- `e^x (1 + x)² ≤ 1` for `x ≤ 0`
  have h3 : Real.exp x * ((1 + x) ^ 2 + 0 ^ 2) ≤ 1 := by
    have h4 := Real.add_one_le_exp (-x / 2)
    have h5 : Real.exp x * Real.exp (-x / 2) ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
    have h6 : (1 + x) ^ 2 ≤ Real.exp (-x / 2) ^ 2 := by
      have h7 := Real.quadratic_le_exp_of_nonneg (x := -x / 2) (by linarith)
      refine sq_le_sq' ?_ ?_ <;> nlinarith [sq_nonneg (x + 4)]
    rw [← h5]
    have := Real.exp_pos x
    nlinarith [mul_le_mul_of_nonneg_left h6 this.le]
  linarith

/-- An antiderivative of `(1 + z)/z²`. -/
noncomputable def primJ (z : ℂ) : ℂ := Complex.log z - z⁻¹

theorem hasDerivAt_primJ {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt primJ ((1 + z) * FJ z) z := by
  have h0 := Complex.slitPlane_ne_zero hz
  refine ((Complex.hasDerivAt_log hz).sub (hasDerivAt_inv h0)).congr_deriv ?_
  unfold FJ; field_simp; ring

theorem integral_curveJ (hc : 0 < c) {a : ℝ} (ha : a ≤ c + 1) :
    ∫ x in a..(c + 1), curveFun (curveJ c) (fun z ↦ TJ.T.deltaExp (fun _ ↦ z) 1 0 * FJ z) x =
      primJ (a + curveJ c a * I) - primJ (a + (-curveJ c a : ℝ) * I) := by
  have hY := isContour_curveJ hc
  have hn : ∀ x, |curveJ c x| = curveJ c x := fun x ↦ abs_of_nonneg (hY.nonneg x)
  have hn' : ∀ x, |-curveJ c x| = curveJ c x := fun x ↦ by rw [abs_neg, hn]
  have hexp : ∀ z ∈ Complex.slitPlane, TJ.T.deltaExp (fun _ ↦ z) 1 0 = 1 + z := fun z hz ↦ by
    refine TJ_exp1 ?_
    by_cases him : z.im = 0
    · have hre : 0 < z.re := (Complex.mem_slitPlane_iff.1 hz).resolve_right (not_not.2 him)
      rw [show z = (z.re : ℂ) from Complex.ext rfl (by simpa using him)]
      exact isRegressive_ofReal hre.le
    · exact isRegressive_of_im_ne_zero him
  have e : ∀ x, curveFun (curveJ c) (fun z ↦ TJ.T.deltaExp (fun _ ↦ z) 1 0 * FJ z) x =
      curveFun (curveJ c) (fun z ↦ (1 + z) * FJ z) x := fun x ↦ by
    unfold curveFun
    beta_reduce
    rw [hexp _ (mem_slitPlane_of_curveJ hc (hn' x)), hexp _ (mem_slitPlane_of_curveJ hc (hn x))]
  simp only [e]
  have hO : Outside (curveJ c) FJ := outside_contour grainJ_pos countJ_pos' (admissible_FJ hc)
  have hYc := hY.continuous
  have hcomp : ∀ W : ℝ → ℝ, Continuous W → (∀ x, |W x| = curveJ c x) →
      Continuous fun x : ℝ ↦ primJ (x + W x * I) := fun W hW hWY ↦
    continuous_iff_continuousAt.2 fun x ↦ ContinuousAt.comp_of_eq
      (hasDerivAt_primJ (mem_slitPlane_of_curveJ hc (hWY x))).continuousAt
      (by fun_prop : ContinuousAt (fun x : ℝ ↦ (x + W x * I : ℂ)) x) rfl
  have hd : ∀ (W : ℝ → ℝ) (w x : ℝ), |W x| = curveJ c x → HasDerivAt W w x →
      HasDerivAt (fun x : ℝ ↦ primJ (x + W x * I))
        ((1 + (x + W x * I)) * FJ (x + W x * I) * (1 + w * I)) x := fun W w x hWx hW ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x + W x * I : ℂ)) (1 + w * I) x :=
      Complex.ofRealCLM.hasDerivAt.add (hW.ofReal_comp.mul_const I)
    have h2 := HasDerivAt.scomp_of_eq x (hasDerivAt_primJ (mem_slitPlane_of_curveJ hc hWx)) h1 rfl
    refine h2.congr_deriv ?_
    rw [smul_eq_mul]; ring
  have hend : curveJ c (c + 1) = 0 := by
    by_contra hne
    have hx : c + 1 ∈ supp (curveJ c) := fun h ↦ hne h.self_of_nhds
    have h4 := re_le_of_growth_le grainJ_pos countJ_pos' hc.le
      (growth_eq_of_supp grainJ_pos countJ_pos' hx (hn _)).le
    rw [re_add] at h4
    linarith
  rw [integral_eq_of_hasDerivAt_off_countable_of_le
    (fun x : ℝ ↦ primJ (x + (-curveJ c x : ℝ) * I) - primJ (x + curveJ c x * I)) _ ha
    (SqrtAnalyticAt.countable hY.sqrtAnalytic)
    ((hcomp _ hYc.neg hn').sub (hcomp _ hYc hn)).continuousOn ?_ ?_]
  · simp only [hend, neg_zero, sub_self, zero_sub, neg_sub]
  · rintro x ⟨-, hx⟩
    have hx := (not_not.1 hx).hasDerivAt
    exact (hd (fun x ↦ -curveJ c x) _ x (hn' x) hx.neg).sub (hd _ _ x (hn x) hx)
  · refine intervalIntegrable_curveFun hY ha fun x _ ↦ Or.inl ⟨?_, ?_⟩
    · exact (analyticAt_const.add analyticAt_id).mul (hO x _ (hn' x).ge)
    · exact (analyticAt_const.add analyticAt_id).mul (hO x _ (hn x).ge)

/-- The Bromwich integral over the part of the curve to the right of `a` tends to `1/2`. -/
theorem tendsto_bromwichJ (hc : 0 < c) :
    Tendsto (fun a ↦ (2 * Real.pi * I)⁻¹ * ∫ x in a..(c + 1),
      curveFun (curveJ c) (fun z ↦ TJ.T.deltaExp (fun _ ↦ z) 1 0 * FJ z) x) atBot
      (𝓝 (1 / 2)) := by
  have hY := isContour_curveJ hc
  have hpos : ∀ a ≤ -12, 0 < curveJ c a := fun a ha ↦ by
    have := curveJ_large hc ha; nlinarith
  -- the direction of the end of the curve
  have harg : Tendsto (fun a : ℝ ↦ Complex.arg (a + curveJ c a * I)) atBot (𝓝 (Real.pi / 2)) := by
    have h1 : Tendsto (fun a ↦ a / curveJ c a) atBot (𝓝 0) := by
      have h2 : Tendsto (fun a : ℝ ↦ 12 * (-a)⁻¹) atBot (𝓝 0) := by
        have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_neg_atBot_atTop
        simpa using this.const_mul 12
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_le_atBot (-12)] with a ha
      have h3 := curveJ_large hc ha
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos a ha), abs_of_neg (by linarith),
        ← div_eq_mul_inv, div_le_div_iff₀ (hpos a ha) (by linarith)]
      nlinarith
    have h4 : Tendsto (fun a : ℝ ↦ ((a / curveJ c a : ℝ) : ℂ) + I) atBot (𝓝 I) := by
      have := ((Complex.continuous_ofReal.tendsto 0).comp h1).add_const I
      simpa using this
    have h5 : ContinuousAt Complex.arg I :=
      Complex.continuousAt_arg (by simp [Complex.mem_slitPlane_iff])
    have h6 := h5.tendsto.comp h4
    rw [Complex.arg_I] at h6
    refine h6.congr' ?_
    filter_upwards [eventually_le_atBot (-12)] with a ha
    have h7 := hpos a ha
    rw [Function.comp_apply, ← Complex.arg_real_mul _ h7]
    congr 1
    have : (curveJ c a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h7.ne'
    push_cast; field_simp
  have hinv : ∀ e : ℝ, |e| = 1 →
      Tendsto (fun a : ℝ ↦ ((a + (e * curveJ c a : ℝ) * I : ℂ))⁻¹) atBot (𝓝 0) := fun e he ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun a : ℝ ↦ (-a)⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2
    filter_upwards [eventually_lt_atBot 0] with a ha
    rw [norm_inv]
    refine inv_anti₀ (by linarith) ?_
    have := Complex.abs_re_le_norm (a + (e * curveJ c a : ℝ) * I : ℂ)
    rwa [re_add, abs_of_neg ha] at this
  have hmain : Tendsto (fun a : ℝ ↦ (2 * Real.pi * I)⁻¹ *
      (2 * (Complex.arg (a + curveJ c a * I) : ℂ) * I -
        ((a + (1 * curveJ c a : ℝ) * I : ℂ))⁻¹ + ((a + (-1 * curveJ c a : ℝ) * I : ℂ))⁻¹)) atBot
      (𝓝 ((2 * Real.pi * I)⁻¹ * (2 * ((Real.pi / 2 : ℝ) : ℂ) * I - 0 + 0))) :=
    (((((Complex.continuous_ofReal.tendsto _).comp harg).const_mul 2).mul_const I |>.sub
      (hinv 1 (by simp))).add (hinv (-1) (by simp))).const_mul _
  have hval : (2 * Real.pi * I : ℂ)⁻¹ * (2 * ((Real.pi / 2 : ℝ) : ℂ) * I - 0 + 0) = 1 / 2 := by
    have := Real.pi_ne_zero
    push_cast; field_simp; ring
  rw [hval] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_le_atBot (-12)] with a ha
  have hslit := mem_slitPlane_of_curveJ hc (abs_of_nonneg (hY.nonneg a))
  have hconj : (a + (-curveJ c a : ℝ) * I : ℂ) = (starRingEnd ℂ) (a + curveJ c a * I) := by simp
  have hlog : Complex.log (a + (-curveJ c a : ℝ) * I) =
      (starRingEnd ℂ) (Complex.log (a + curveJ c a * I)) := by
    rw [hconj, Complex.log_conj _ (Complex.mem_slitPlane_iff_arg.1 hslit).1]
  have hsub : Complex.log (a + curveJ c a * I) - Complex.log (a + (-curveJ c a : ℝ) * I) =
      2 * (Complex.arg (a + curveJ c a * I) : ℂ) * I := by
    rw [hlog, Complex.sub_conj, Complex.log_im]; push_cast; ring
  rw [integral_curveJ hc (by linarith), ← hsub, one_mul, neg_one_mul]
  unfold primJ
  ring

/-- **Theorem 5.2 as printed is not correct.** For the time scale `TJ` and every `c > 0`, the
function `F(z) = 1/z²` is holomorphic on `Re_m(z) ≥ c`, bounded there, tends to `0`, and is
absolutely integrable over the curve. The limit in (5.2) at `t = 1` is `1/2`. But every
rd-continuous function of exponential order with the transform `F` has the value `1` there. -/
theorem theorem_5_2_counterexample (hc : 0 < c) :
    Admissible grainJ (fun k ↦ (countJ k : ℝ)) c FJ ∧
    (∃ M, ∀ z : ℂ, growth grainJ (fun k ↦ (countJ k : ℝ)) c ≤
      growth grainJ (fun k ↦ (countJ k : ℝ)) z → ‖FJ z‖ ≤ M) ∧
    WeightedIntegrable grainJ (fun k ↦ (countJ k : ℝ)) c 0 FJ ∧
    Tendsto (fun a ↦ (2 * Real.pi * I)⁻¹ * ∫ x in a..(c + 1),
      curveFun (contour grainJ (fun k ↦ (countJ k : ℝ)) c)
        (fun z ↦ TJ.T.deltaExp (fun _ ↦ z) 1 0 * FJ z) x) atBot (𝓝 (1 / 2)) ∧
    ∀ f : ℝ → ℂ, TJ.T.IsRdContinuous f → (∃ a, 0 ≤ a ∧ ExpOrder TJ.T a f) →
      (∀ s ∈ component grainJ (fun k ↦ (countJ k : ℝ)) c, HasLaplace TJ.T f s (FJ s)) →
        f 1 = 1 := by
  refine ⟨admissible_FJ hc, bounded_FJ hc, integrable_FJ hc, tendsto_bromwichJ hc, ?_⟩
  rintro f hf ⟨a, ha, hfo⟩ h
  refine eq_one_of_hasLaplace hf ha hfo ?_
  filter_upwards [eventually_gt_atTop c] with s hs
  refine h s ?_
  change growth _ _ _ < growth _ _ _
  rw [growthJ_real hc.le, growthJ_real (hc.le.trans hs.le), levelJ, levelJ]
  have := Real.exp_lt_exp.2 hs
  gcongr

end ErgodicLaplace
