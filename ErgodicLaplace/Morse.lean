/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Region
import ErgodicLaplace.Holes

/-!
# Section 3: the Morse function (3.3) and connectedness

## Main statements

* `equation_3_4`: the critical points of the function `f` of (3.3) are the real points with
  `m* + ∑ mᵢ dᵢ / (1 + mᵢ x) = 0`. The paper prints an extra factor `2`, which belongs to `f²`.
* `equation_3_3_morse`: every critical point of `f` is a nondegenerate saddle.
* `component_isPreconnected`, `component_holes`: each solution set of (3.2) is connected, and its
  complement has one more component than there are saddles above its level.
-/

open Set Filter Topology

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW

/-! ### The function (3.3) -/

section Morse

variable {J : Type*} [Fintype J] {m : J → ℝ} {a : ℝ} {d : J → ℝ} {c : ℝ}

/-- The function `f` of (3.3); `a` is `m* = ∑ c* m*`. -/
noncomputable def morse (m : J → ℝ) (a : ℝ) (d : J → ℝ) (c x y : ℝ) : ℝ :=
  Real.exp (a * (-x + c)) *
    ∏ i, (‖(1 + (m i : ℂ) * c) / (1 + (m i : ℂ) * (⟨x, y⟩ : ℂ))‖) ^ d i

theorem norm_sq_factor (r x y : ℝ) :
    ‖1 + (r : ℂ) * (⟨x, y⟩ : ℂ)‖ ^ 2 = (1 + r * x) ^ 2 + (r * y) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

theorem norm_factor (r x y : ℝ) :
    ‖1 + (r : ℂ) * (⟨x, y⟩ : ℂ)‖ = Real.sqrt ((1 + r * x) ^ 2 + (r * y) ^ 2) := by
  rw [← norm_sq_factor, Real.sqrt_sq (norm_nonneg _)]

/-- `f = √(profile(c) / profile(z))`: the function `profile` is a multiple of `1/f²`, whence the
factor `2` in its critical point equation. -/
theorem morse_sq (hm : ∀ i, 0 < m i) (hc : 0 ≤ c) (x y : ℝ) :
    morse m a d c x y ^ 2 = profile m (2 * a) d c 0 / profile m (2 * a) d x y := by
  have hfac : ∀ i, ((‖(1 + (m i : ℂ) * c) / (1 + (m i : ℂ) * (⟨x, y⟩ : ℂ))‖) ^ d i) ^ 2 =
      ((1 + m i * c) ^ 2 + (m i * 0) ^ 2) ^ d i / ((1 + m i * x) ^ 2 + (m i * y) ^ 2) ^ d i := by
    intro i
    have h1 : ‖(1 : ℂ) + (m i : ℂ) * c‖ = 1 + m i * c := by
      have : (1 : ℂ) + (m i : ℂ) * c = ((1 + m i * c : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg]
      have := mul_nonneg (hm i).le hc; linarith
    rw [norm_div, h1, norm_factor, ← Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (by
        have := mul_nonneg (hm i).le hc; linarith) (Real.sqrt_nonneg _)), mul_comm (d i),
      Real.rpow_mul (div_nonneg (by
        have := mul_nonneg (hm i).le hc; linarith) (Real.sqrt_nonneg _))]
    congr 1
    push_cast
    rw [Real.rpow_two, div_pow, Real.sq_sqrt (by positivity)]
    simp
  unfold morse profile
  rw [mul_pow, ← Finset.prod_pow, Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_div_distrib,
    mul_div_mul_comm, ← Real.exp_sub, ← Real.exp_nat_mul]
  congr 2
  push_cast; ring

theorem morse_nonneg (x y : ℝ) : 0 ≤ morse m a d c x y :=
  mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

theorem morse_eq (hm : ∀ i, 0 < m i) (hc : 0 ≤ c) (x y : ℝ) :
    morse m a d c x y = Real.sqrt (profile m (2 * a) d c 0 / profile m (2 * a) d x y) := by
  rw [← morse_sq hm hc, Real.sqrt_sq (morse_nonneg _ _)]

theorem morse_pos (hm : ∀ i, 0 < m i) (hc : 0 ≤ c) {x y : ℝ} (h : RegAt m x y) :
    0 < morse m a d c x y := by
  rw [morse_eq hm hc]
  exact Real.sqrt_pos.2 (div_pos (profile_level_pos hm hc) (profile_pos h))

/-- The derivative of `√(K / p)`. -/
theorem hasDerivAt_sqrt_div {p : ℝ → ℝ} {K q u : ℝ} (hK : 0 < K) (hp : 0 < p u)
    (h : HasDerivAt p (p u * q) u) :
    HasDerivAt (fun x ↦ Real.sqrt (K / p x)) (Real.sqrt (K / p u) * (-(q / 2))) u := by
  have h1 : HasDerivAt (fun x ↦ Real.sqrt (K / p x))
      ((0 * p u - K * (p u * q)) / p u ^ 2 / (2 * Real.sqrt (K / p u))) u :=
    ((hasDerivAt_const u K).fun_div h hp.ne').sqrt (div_pos hK hp).ne'
  refine h1.congr_deriv ?_
  have h2 : 0 < Real.sqrt (K / p u) := Real.sqrt_pos.2 (div_pos hK hp)
  have h3 := Real.sq_sqrt (div_pos hK hp).le
  rw [div_eq_iff (mul_pos two_pos h2).ne']
  have h4 : Real.sqrt (K / p u) * (-(q / 2)) * (2 * Real.sqrt (K / p u)) =
      -q * (Real.sqrt (K / p u) ^ 2) := by ring
  rw [h4, h3]
  field_simp
  ring

theorem hasDerivAt_morse_x (hm : ∀ i, 0 < m i) (hc : 0 ≤ c) {x y : ℝ} (h : RegAt m x y) :
    HasDerivAt (fun x ↦ morse m a d c x y)
      (morse m a d c x y * (-(logDx m (2 * a) d x y / 2))) x := by
  simp only [morse_eq hm hc]
  exact hasDerivAt_sqrt_div (p := fun x ↦ profile m (2 * a) d x y) (profile_level_pos hm hc)
    (profile_pos h) (hasDerivAt_profile_x h)

theorem hasDerivAt_morse_y (hm : ∀ i, 0 < m i) (hc : 0 ≤ c) {x y : ℝ} (h : RegAt m x y) :
    HasDerivAt (fun y ↦ morse m a d c x y)
      (morse m a d c x y * (-(logDy m d x y / 2))) y := by
  simp only [morse_eq hm hc]
  exact hasDerivAt_sqrt_div (p := fun y ↦ profile m (2 * a) d x y) (profile_level_pos hm hc)
    (profile_pos h) (hasDerivAt_profile_y h)

/-- **Equation (3.4), corrected.** The critical points of the function `f` of (3.3) are the points
`(x, 0)` with `m* + ∑ mᵢ dᵢ / (1 + mᵢ x) = 0`. The paper has `m* + 2 ∑ …`; the factor `2` is right
for `f²` with `2 m*` in place of `m*`. -/
theorem equation_3_4 [Nonempty J] (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hc : 0 ≤ c) {x y : ℝ}
    (h : RegAt m x y) :
    (deriv (fun x ↦ morse m a d c x y) x = 0 ∧ deriv (fun y ↦ morse m a d c x y) y = 0) ↔
      y = 0 ∧ a + ∑ i, m i * d i / (1 + m i * x) = 0 := by
  have h1 := equation_4_1 (A := 2 * a) hm hd h
  rw [(hasDerivAt_profile_x h).deriv, (hasDerivAt_profile_y h).deriv,
    mul_eq_zero_iff_left (profile_pos h).ne', mul_eq_zero_iff_left (profile_pos h).ne'] at h1
  rw [(hasDerivAt_morse_x hm hc h).deriv, (hasDerivAt_morse_y hm hc h).deriv,
    mul_eq_zero_iff_left (morse_pos hm hc h).ne', mul_eq_zero_iff_left (morse_pos hm hc h).ne']
  have h2 : ErgodicPSW.slope m (2 * a) d x = 0 ↔ a + ∑ i, m i * d i / (1 + m i * x) = 0 := by
    unfold ErgodicPSW.slope
    constructor <;> intro h <;> linarith
  rw [← h2, ← h1]
  constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith

/-- **`f` is a Morse function** and all its critical points are saddles: at a critical point the
Hessian determinant of `f` is negative. -/
theorem equation_3_3_morse [Nonempty J] (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hc : 0 ≤ c)
    {x : ℝ} (h : RegAt m x 0) (hx : a + ∑ i, m i * d i / (1 + m i * x) = 0) :
    deriv (fun x ↦ deriv (fun x ↦ morse m a d c x 0) x) x *
        deriv (fun y ↦ deriv (fun y ↦ morse m a d c x y) y) 0 -
      deriv (fun x ↦ deriv (fun y ↦ morse m a d c x y) 0) x ^ 2 < 0 := by
  have hs : ErgodicPSW.slope m (2 * a) d x = 0 := by unfold ErgodicPSW.slope; linarith
  have hpos := morse_pos (a := a) (d := d) hm hc h
  have hcurv := curv_pos hm hd h
  have hcx : Tendsto (fun x' : ℝ ↦ (x', (0 : ℝ))) (𝓝 x) (𝓝 (x, 0)) :=
    (Continuous.prodMk_left 0).tendsto x
  have hcy : Tendsto (fun y' : ℝ ↦ (x, y')) (𝓝 0) (𝓝 (x, 0)) :=
    (Continuous.prodMk_right x).tendsto 0
  have hxx : HasDerivAt (fun x ↦ deriv (fun x ↦ morse m a d c x 0) x)
      (morse m a d c x 0 * (curv m d x / 2)) x := by
    have h1 := (hasDerivAt_morse_x (a := a) (d := d) hm hc h).mul
      ((hasDerivAt_slope (A := 2 * a) (d := d) (regAt_real.1 h)).div_const 2).neg
    refine (h1.congr_deriv (by rw [logDx_real, hs]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [hcx.eventually h.eventually] with x' hx'
    rw [(hasDerivAt_morse_x hm hc hx').deriv, logDx_real]; rfl
  have hlogDy : HasDerivAt (fun y ↦ logDy m d x y) (curv m d x) 0 := by
    have h1 := hasDerivAt_yy (A := 0) (d := d) h
    have h2 : HasDerivAt (fun y ↦ (profile m 0 d x y)⁻¹ *
        deriv (fun y ↦ profile m 0 d x y) y) (curv m d x) 0 := by
      have h3 := ((hasDerivAt_profile_y (A := 0) (d := d) h).fun_inv (profile_pos h).ne').mul h1
      refine h3.congr_deriv ?_
      have h4 : logDy m d x 0 = 0 := by simp [logDy]
      rw [(hasDerivAt_profile_y h).deriv, h4]
      have := (profile_pos (A := 0) (d := d) h).ne'
      field_simp; ring
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hcy.eventually h.eventually] with y' hy'
    rw [(hasDerivAt_profile_y hy').deriv, inv_mul_cancel_left₀ (profile_pos hy').ne']
  have hyy : HasDerivAt (fun y ↦ deriv (fun y ↦ morse m a d c x y) y)
      (morse m a d c x 0 * (-(curv m d x / 2))) 0 := by
    have h1 := (hasDerivAt_morse_y (a := a) (d := d) hm hc h).mul (hlogDy.div_const 2).neg
    have h0 : logDy m d x 0 = 0 := by simp [logDy]
    refine (h1.congr_deriv (by rw [h0]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [hcy.eventually h.eventually] with y' hy'
    rw [(hasDerivAt_morse_y hm hc hy').deriv]; rfl
  have hyx : HasDerivAt (fun x ↦ deriv (fun y ↦ morse m a d c x y) 0) 0 x := by
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hcx.eventually h.eventually] with x' hx'
    rw [(hasDerivAt_morse_y hm hc hx').deriv]; simp [logDy]
  rw [hxx.deriv, hyy.deriv, hyx.deriv]
  have := mul_pos (mul_pos hpos hpos) (mul_pos hcurv hcurv)
  nlinarith

end Morse

/-! ### Connectedness of the solution sets of (3.2) -/

variable {ι : Type*} [Fintype ι] {m : ι → ℝ × Bool} {v : ι → ℝ} {c : ℝ}

theorem growth_sq (m : ι → ℝ × Bool) (v : ι → ℝ) (z : ℂ) :
    growth m v z ^ 2 = profile (fun k : Scattered m ↦ (m k).1) (intervalRate m v)
      (fun k ↦ v k) z.re z.im := by
  unfold growth profile intervalRate
  rw [mul_pow, ← Real.exp_nat_mul, ← Finset.prod_pow]
  congr 1
  · congr 1; push_cast; ring
  · rw [Finset.prod_subtype (p := fun k ↦ (m k).2 = false) _ (by simp)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← norm_sq_factor, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _), mul_comm ((2 : ℕ) : ℝ)]

theorem component_eq_superlevel (m : ι → ℝ × Bool) (v : ι → ℝ) (c : ℝ) :
    component m v c = {z : ℂ | profile (fun k : Scattered m ↦ (m k).1) (intervalRate m v)
      (fun k ↦ v k) c 0 < profile (fun k : Scattered m ↦ (m k).1) (intervalRate m v)
      (fun k ↦ v k) z.re z.im} := by
  ext z
  have h := growth_sq m v (c : ℂ)
  rw [Complex.ofReal_re, Complex.ofReal_im] at h
  rw [component, mem_ofPred_eq, mem_ofPred_eq, ← h, ← growth_sq,
    sq_lt_sq₀ (growth_nonneg _ _ _) (growth_nonneg _ _ _)]

theorem intervalRate_nonneg (hm : ∀ k, 0 < (m k).1) (hv : ∀ k, 0 < v k) :
    0 ≤ intervalRate m v :=
  mul_nonneg two_pos.le (Finset.sum_nonneg fun k _ ↦ (mul_pos (hv k) (hm k)).le)

/-- **The solution set of (3.2) is connected.** Multiple connectedness means that the complement
is disconnected; see `component_holes`. -/
theorem component_isPreconnected (hm : ∀ k, 0 < (m k).1) (hv : ∀ k, 0 < v k)
    [Nonempty (Scattered m)] (hc : 0 ≤ c) : IsPreconnected (component m v c) := by
  rw [component_eq_superlevel]
  exact isPreconnected_superlevel (fun k : Scattered m ↦ hm k) (fun k ↦ hv k)
    (intervalRate_nonneg hm hv) hc

/-- **Disconnections happen at saddles.** The complement of the solution set of (3.2) has one more
component than there are saddles of `f` at which `f < 1`. -/
theorem component_holes (hm : ∀ k, 0 < (m k).1) (hv : ∀ k, 0 < v k)
    [Nonempty (Scattered m)] (hc : 0 ≤ c) :
    Nat.card (ConnectedComponents ((component m v c)ᶜ : Set ℂ)) =
      (saddlesAbove (fun k : Scattered m ↦ (m k).1) (intervalRate m v) (fun k ↦ v k) c).ncard +
        1 := by
  rw [← card_holes (fun k : Scattered m ↦ hm k) (fun k ↦ hv k) (intervalRate_nonneg hm hv) hc,
    component_eq_superlevel]
  have h : ∀ (g : ℂ → ℝ) (K : ℝ), {z : ℂ | K < g z}ᶜ = {z | g z ≤ K} := fun g K ↦ by
    ext z; exact not_lt (a := K) (b := g z)
  rw [h]

end ErgodicLaplace
