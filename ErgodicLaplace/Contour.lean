/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Holes
import ErgodicLaplace.SqrtAnalytic

/-!
# Section 5: the contour `Re_m(z) = c`

Let `profile m A d x y` be the square of the left-hand side of (3.2) at `z = x + i y`. For every
`x` it is increasing in `|y|`, so the level set `profile = K` consists of the graphs of `Y` and `-Y`
over the set of all `x` with `profile m A d x 0 ≤ K`. We call `Y = height m A d K`, and put `Y = 0`
for all other `x`.

## Main statements

* `profile_le_iff`, `profile_height`: the level set is `|y| = Y(x)`.
* `sqrtAnalyticAt_height`: `Y` is locally the square root of a real analytic function. This also
  holds at the points where the contour meets the real axis, and also if `K` is the level of a
  saddle.
* `exists_left`: arbitrarily large boxes that cut the contour only at their left side.
-/

open Set Filter Topology

open scoped ContDiff

namespace ErgodicLaplace

open ErgodicPSW

variable {J : Type*} [Fintype J] {m : J → ℝ} {A : ℝ} {d : J → ℝ} {K : ℝ}

/-- The contour is given by `|y| = Y(x)`. -/
noncomputable def height (m : J → ℝ) (A : ℝ) (d : J → ℝ) (K x : ℝ) : ℝ :=
  sSup {y | 0 ≤ y ∧ profile m A d x y ≤ K}

theorem height_nonneg (x : ℝ) : 0 ≤ height m A d K x :=
  Real.sSup_nonneg fun _ h ↦ h.1

theorem continuous_profile_right (hd : ∀ i, 0 < d i) (x : ℝ) :
    Continuous fun y ↦ profile m A d x y := by
  unfold profile
  exact continuous_const.mul (continuous_finsetProd _ fun i _ ↦
    (by fun_prop : Continuous fun y : ℝ ↦ (1 + m i * x) ^ 2 + (m i * y) ^ 2).rpow_const
      fun _ ↦ Or.inr (hd i).le)

theorem continuous_profile_left (hd : ∀ i, 0 < d i) (y : ℝ) :
    Continuous fun x ↦ profile m A d x y := by
  unfold profile
  exact (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (A * x)).mul (continuous_finsetProd _
    fun i _ ↦ (by fun_prop : Continuous fun x : ℝ ↦ (1 + m i * x) ^ 2 + (m i * y) ^ 2).rpow_const
      fun _ ↦ Or.inr (hd i).le)

theorem profile_strictMono (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) [Nonempty J] (x : ℝ)
    {y y' : ℝ} (h0 : 0 ≤ y) (h : y < y') : profile m A d x y < profile m A d x y' := by
  have key : ∀ i, (1 + m i * x) ^ 2 + (m i * y) ^ 2 < (1 + m i * x) ^ 2 + (m i * y') ^ 2 :=
    fun i ↦ by
      have h1 := mul_lt_mul_of_pos_left h (hm i)
      have h2 := mul_nonneg (hm i).le h0
      nlinarith
  have hreg : RegAt m x y' := fun i ↦ lt_of_le_of_lt (by positivity) (key i)
  by_cases hr : RegAt m x y
  · unfold profile
    refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
    exact Finset.prod_lt_prod_of_nonempty₀ (fun i _ ↦ Real.rpow_pos_of_pos (hr i) _)
      (fun i _ ↦ Real.rpow_lt_rpow (hr i).le (key i) (hd i)) Finset.univ_nonempty
  · have : profile m A d x y = 0 := by
      by_contra h1; exact hr (regAt_of_profile_ne_zero hd h1)
    rw [this]; exact profile_pos hreg

theorem height_eq_zero (hd : ∀ i, 0 < d i) {x : ℝ} (h : K < profile m A d x 0) :
    height m A d K x = 0 := by
  have : {y | 0 ≤ y ∧ profile m A d x y ≤ K} = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy ↦ ?_
    have := profile_mono (m := m) (A := A) hd x (y := 0) (y' := y) (by simp)
    linarith [hy.2]
  rw [height, this, Real.sSup_empty]

section

variable (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hA : 0 ≤ A) [Nonempty J]

include hm hd hA

theorem height_mem {x : ℝ} (h : profile m A d x 0 ≤ K) :
    IsGreatest {y | 0 ≤ y ∧ profile m A d x y ≤ K} (height m A d K x) := by
  obtain ⟨H, hH, h1⟩ := exists_height (A := A) hm hd hA x K
  have hb : BddAbove {y | 0 ≤ y ∧ profile m A d x y ≤ K} := ⟨H, fun y hy ↦ by
    by_contra hlt
    exact absurd hy.2 (not_le.2 (h1 x le_rfl y ((not_le.1 hlt).le.trans (le_abs_self y))))⟩
  have hc : Continuous fun y ↦ profile m A d x y :=
    continuous_profile_right hd x
  have hcl : IsClosed {y | 0 ≤ y ∧ profile m A d x y ≤ K} :=
    isClosed_Ici.inter (isClosed_le hc continuous_const)
  exact ⟨hcl.csSup_mem ⟨0, le_rfl, h⟩ hb, fun y hy ↦ le_csSup hb hy⟩

/-- Below the contour. -/
theorem profile_le_iff {x : ℝ} (h : profile m A d x 0 ≤ K) (y : ℝ) :
    profile m A d x y ≤ K ↔ |y| ≤ height m A d K x := by
  have h1 := height_mem hm hd hA h
  constructor
  · intro h2
    exact h1.2 ⟨abs_nonneg y, (profile_mono hd x (by simp)).trans h2⟩
  · intro h2
    exact (profile_mono hd x (h2.trans (le_abs_self _))).trans h1.1.2

/-- On the contour. -/
theorem profile_height {x : ℝ} (h : profile m A d x 0 ≤ K) :
    profile m A d x (height m A d K x) = K := by
  have h1 := height_mem hm hd hA h
  refine le_antisymm h1.1.2 (not_lt.1 fun h2 ↦ ?_)
  have hc : Continuous fun y ↦ profile m A d x y :=
    continuous_profile_right hd x
  obtain ⟨y, hy1, hy2⟩ := (hc.continuousAt.eventually_lt_const h2 |>.filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (height m A d K x)))).exists
  exact absurd (h1.2 ⟨(height_nonneg x).trans (le_of_lt hy2), hy1.le⟩) (not_le.2 hy2)

theorem height_eq {x y : ℝ} (hy : 0 ≤ y) (h : profile m A d x y = K) :
    height m A d K x = y := by
  have h0 : profile m A d x 0 ≤ K := (profile_mono hd x (by simp)).trans h.le
  have h1 := (profile_le_iff hm hd hA h0 y).1 h.le
  rw [abs_of_nonneg hy] at h1
  refine le_antisymm (not_lt.1 fun h2 ↦ ?_) h1
  have := profile_strictMono (A := A) hm hd x hy h2
  rw [h, profile_height hm hd hA h0] at this
  exact lt_irrefl _ this

/-- Outside the contour, including points on it. -/
theorem le_profile_iff {x : ℝ} (h : profile m A d x 0 ≤ K) (y : ℝ) :
    K ≤ profile m A d x y ↔ height m A d K x ≤ |y| := by
  constructor
  · intro h1
    by_contra h2
    have h3 := profile_strictMono (A := A) hm hd x (abs_nonneg y) (not_le.1 h2)
    rw [profile_height hm hd hA h] at h3
    have h4 := profile_mono (m := m) (A := A) hd x (y := y) (y' := |y|) (by simp)
    linarith
  · intro h1
    rw [← profile_height hm hd hA h]
    exact profile_mono hd x (by rwa [abs_of_nonneg (height_nonneg x)])

theorem le_profile_of_height_le {x y : ℝ} (h : height m A d K x ≤ |y|) :
    K ≤ profile m A d x y := by
  rcases le_total (profile m A d x 0) K with h0 | h0
  · exact (le_profile_iff hm hd hA h0 y).2 h
  · exact h0.trans (profile_mono hd x (by simp))

/-- The contour is locally the graph of the square root of an analytic function. -/
theorem sqrtAnalyticAt_height (hK : 0 < K) (x₀ : ℝ) : SqrtAnalyticAt (height m A d K) x₀ := by
  rcases lt_or_ge K (profile m A d x₀ 0) with h0 | h0
  · refine ⟨fun _ ↦ 0, analyticAt_const, ?_⟩
    have hc : Continuous fun x ↦ profile m A d x 0 :=
      continuous_profile_left hd 0
    filter_upwards [hc.continuousAt.eventually_const_lt h0] with x hx
    rw [height_eq_zero hd hx, Real.sqrt_zero]
  set Y₀ := height m A d K x₀
  have hY₀ : profile m A d x₀ Y₀ = K := profile_height hm hd hA h0
  have hreg : RegAt m x₀ Y₀ := regAt_of_profile_ne_zero hd (by rw [hY₀]; exact hK.ne')
  let f : ℝ × ℝ → ℝ := fun p ↦ A * p.1 + ∑ i, d i * Real.log ((1 + m i * p.1) ^ 2 + m i ^ 2 * p.2)
  have hreg' : ∀ i, 0 < (1 + m i * x₀) ^ 2 + m i ^ 2 * Y₀ ^ 2 := fun i ↦ by
    have := hreg i; rwa [mul_pow] at this
  have hf : ContDiffAt ℝ ω f (x₀, Y₀ ^ 2) := by
    refine (contDiffAt_const.mul contDiffAt_fst).add (ContDiffAt.sum fun i _ ↦
      contDiffAt_const.mul (ContDiffAt.log ?_ (hreg' i).ne'))
    fun_prop
  have hfu : HasDerivAt (fun u ↦ f (x₀, u))
      (∑ i, d i * (m i ^ 2 / ((1 + m i * x₀) ^ 2 + m i ^ 2 * Y₀ ^ 2))) (Y₀ ^ 2) := by
    refine (HasDerivAt.fun_sum fun i _ ↦ ?_).const_add _
    refine HasDerivAt.const_mul _ (HasDerivAt.log ?_ (hreg' i).ne')
    simpa using ((hasDerivAt_id (Y₀ ^ 2)).const_mul (m i ^ 2)).const_add ((1 + m i * x₀) ^ 2)
  have hpos : 0 < ∑ i, d i * (m i ^ 2 / ((1 + m i * x₀) ^ 2 + m i ^ 2 * Y₀ ^ 2)) :=
    Finset.sum_pos (fun i _ ↦ by
      have := hreg' i; have := hm i; have := hd i; positivity) Finset.univ_nonempty
  have hinv : (fderiv ℝ f (x₀, Y₀ ^ 2) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    have h1 : HasFDerivAt (fun u ↦ f (x₀, u)) (fderiv ℝ f (x₀, Y₀ ^ 2) ∘L .inr ℝ ℝ ℝ) (Y₀ ^ 2) :=
      (hf.differentiableAt (by simp)).hasFDerivAt.comp (Y₀ ^ 2) (hasFDerivAt_prodMk_right x₀ _)
    rw [h1.unique hfu.hasFDerivAt]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hpos.ne'), by ext; simp⟩
  set U := hf.implicitFunction (by simp) hinv
  have hU : ContDiffAt ℝ ω U x₀ := hf.contDiffAt_implicitFunction (by simp) hinv
  have hU0 : U x₀ = Y₀ ^ 2 := hf.implicitFunction_apply_self (by simp) hinv
  refine ⟨U, hU.analyticAt, ?_⟩
  have hf0 : Real.exp (f (x₀, Y₀ ^ 2)) = K := by
    rw [← hY₀, profile_eq_exp hreg]; simp only [f, mul_pow]
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ i, 0 < (1 + m i * x) ^ 2 + m i ^ 2 * U x := eventually_all.2 fun i ↦ by
    have hcU := hU.continuousAt
    have : ContinuousAt (fun x ↦ (1 + m i * x) ^ 2 + m i ^ 2 * U x) x₀ := by fun_prop
    exact this.eventually_const_lt (by simpa only [hU0] using hreg' i)
  filter_upwards [hf.eventually_apply_implicitFunction (by simp) hinv, h1] with x h2 h3
  have h4 : Real.exp (f (x, U x)) = K := by rw [← hf0]; exact congrArg _ h2
  rcases le_or_gt 0 (U x) with h5 | h5
  · refine height_eq hm hd hA (Real.sqrt_nonneg _) ?_
    have h6 : RegAt m x (√(U x)) := fun i ↦ by rw [mul_pow, Real.sq_sqrt h5]; exact h3 i
    rw [profile_eq_exp h6, ← h4]
    simp only [f, mul_pow, Real.sq_sqrt h5]
  · rw [Real.sqrt_eq_zero_of_nonpos h5.le]
    refine height_eq_zero hd ?_
    have h7 : ∀ i, (1 + m i * x) ^ 2 + m i ^ 2 * U x < (1 + m i * x) ^ 2 + (m i * 0) ^ 2 :=
      fun i ↦ by have := hm i; nlinarith [pow_pos this 2]
    have h6 : RegAt m x 0 := fun i ↦ (h3 i).trans (h7 i)
    rw [profile_eq_exp h6, ← h4]
    refine Real.exp_lt_exp.2 (add_lt_add_right (Finset.sum_lt_sum_of_nonempty
      Finset.univ_nonempty fun i _ ↦ ?_) _)
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (h3 i) (h7 i)) (hd i)

theorem continuous_height (hK : 0 < K) : Continuous (height m A d K) :=
  SqrtAnalyticAt.continuous (sqrtAnalyticAt_height hm hd hA hK)

end

end ErgodicLaplace
