/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Residues51

/-!
# Example 5.1, third part: the partial fraction series of `F`

For `|x| ≤ 1` and `z` not a pole,
`cosh (x √z) / (z cosh √z) = 1/z + ∑ cₙ(x) / (z - pₙ)`, where `pₙ` are the poles and `cₙ(x)` the
residues. The paper takes the sum over the residues for the inverse transform without a proof. We
get the series from the Fourier series of `(1 - cosh (y w) / cosh w) e^{-i π y / 2}` on `[-1, 1]`,
which is a continuous function of period `2`.

## Main statements

* `hasSum_F51`: the series.
-/

open Set Filter Topology MeasureTheory

open Complex (I)

namespace ErgodicLaplace

/-- `(k + 1/2) π` for an integer `k`. -/
noncomputable def omegaZ (k : ℤ) : ℝ := (k + 1 / 2) * Real.pi

theorem omegaZ_nat (n : ℕ) : omegaZ n = omega n := by simp [omegaZ, omega]

theorem omegaZ_neg (n : ℕ) : omegaZ (-(n + 1)) = -omega n := by
  unfold omegaZ omega; push_cast; ring

theorem omegaZ_ne (k : ℤ) : omegaZ k ≠ 0 := by
  refine mul_ne_zero (fun h ↦ ?_) Real.pi_ne_zero
  have h1 : (2 * k + 1 : ℝ) = 0 := by linarith
  have h2 : 2 * k + 1 = 0 := by exact_mod_cast h1
  omega

theorem exp_omegaZ (k : ℤ) : Complex.exp (omegaZ k * I) ^ 2 = -1 := by
  rw [← Complex.exp_nat_mul]
  have : ((2 : ℕ) : ℂ) * (omegaZ k * I) = Real.pi * I + k * (2 * Real.pi * I) := by
    unfold omegaZ; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem exp_omega (n : ℕ) : Complex.exp (omega n * I) = (-1) ^ n * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_omega, sin_omega]
  push_cast; ring

theorem integral_exp_sym {α : ℂ} (hα : α ≠ 0) :
    ∫ y in (-1 : ℝ)..1, Complex.exp (α * y) = (Complex.exp α - Complex.exp (-α)) / α := by
  rw [integral_exp_mul_complex hα]; simp

variable {w : ℂ}

/-- The function with period `2`. -/
noncomputable def per (w : ℂ) (y : ℝ) : ℂ :=
  (1 - Complex.cosh (y * w) / Complex.cosh w) * Complex.exp (-(Real.pi / 2 * y : ℝ) * I)

/-- The Fourier coefficients. -/
noncomputable def coefZ (w : ℂ) (k : ℤ) : ℂ :=
  -I * Complex.exp (omegaZ k * I) * w ^ 2 / (omegaZ k * (w ^ 2 + omegaZ k ^ 2))

theorem integral_per (hc : Complex.cosh w ≠ 0) (k : ℤ) (hk : w ^ 2 + (omegaZ k : ℂ) ^ 2 ≠ 0) :
    ∫ y in (-1 : ℝ)..1, (1 - Complex.cosh (y * w) / Complex.cosh w) *
      Complex.exp (-(omegaZ k : ℂ) * I * y) = 2 * coefZ w k := by
  have hω : (omegaZ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (omegaZ_ne k)
  have hprod : (w - omegaZ k * I) * (w + omegaZ k * I) = w ^ 2 + (omegaZ k : ℂ) ^ 2 := by
    linear_combination (-(omegaZ k : ℂ) ^ 2) * Complex.I_sq
  have h1 : w - omegaZ k * I ≠ 0 := fun h ↦ hk (by rw [← hprod, h, zero_mul])
  have h2 : w + omegaZ k * I ≠ 0 := fun h ↦ hk (by rw [← hprod, h, mul_zero])
  have h2' : -w - omegaZ k * I ≠ 0 := fun h ↦ h2 (by linear_combination -h)
  have h3 : -(omegaZ k : ℂ) * I ≠ 0 := mul_ne_zero (neg_ne_zero.2 hω) Complex.I_ne_zero
  have e : ∀ y : ℝ, (1 - Complex.cosh (y * w) / Complex.cosh w) *
      Complex.exp (-(omegaZ k : ℂ) * I * y) = Complex.exp (-(omegaZ k : ℂ) * I * y) -
        (2 * Complex.cosh w)⁻¹ * (Complex.exp ((w - omegaZ k * I) * y) +
          Complex.exp ((-w - omegaZ k * I) * y)) := fun y ↦ by
    have a1 : Complex.exp ((w - omegaZ k * I) * y) =
        Complex.exp (y * w) * Complex.exp (-(omegaZ k : ℂ) * I * y) := by
      rw [← Complex.exp_add]; congr 1; ring
    have a2 : Complex.exp ((-w - omegaZ k * I) * y) =
        Complex.exp (-(y * w)) * Complex.exp (-(omegaZ k : ℂ) * I * y) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [a1, a2, Complex.cosh.eq_1 (y * w), mul_inv]
    field_simp
  simp only [e]
  have hi : ∀ α : ℂ, IntervalIntegrable (fun y : ℝ ↦ Complex.exp (α * y)) volume (-1) 1 :=
    fun α ↦ (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (α * y)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi _) (((hi _).add (hi _)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi _) (hi _),
    integral_exp_sym h3, integral_exp_sym h1, integral_exp_sym h2']
  have hE := exp_omegaZ k
  set E := Complex.exp (omegaZ k * I) with hEdef
  have hEinv : Complex.exp (-(omegaZ k : ℂ) * I) = -E := by
    have h4 : Complex.exp (-(omegaZ k : ℂ) * I) * E = 1 := by
      rw [hEdef, ← Complex.exp_add]; simp
    have hE0 : E ≠ 0 := Complex.exp_ne_zero _
    refine mul_right_cancel₀ hE0 ?_
    rw [h4]; linear_combination hE
  have b1 : Complex.exp (-(-(omegaZ k : ℂ) * I)) = E := by rw [hEdef]; congr 1; ring
  have b2 : Complex.exp (w - omegaZ k * I) = Complex.exp w * -E := by
    rw [← hEinv, ← Complex.exp_add]; congr 1; ring
  have b3 : Complex.exp (-(w - omegaZ k * I)) = Complex.exp (-w) * E := by
    rw [hEdef, ← Complex.exp_add]; congr 1; ring
  have b4 : Complex.exp (-w - omegaZ k * I) = Complex.exp (-w) * -E := by
    rw [← hEinv, ← Complex.exp_add]; congr 1; ring
  have b5 : Complex.exp (-(-w - omegaZ k * I)) = Complex.exp w * E := by
    rw [hEdef, ← Complex.exp_add]; congr 1; ring
  have hcosh : Complex.exp w + Complex.exp (-w) = 2 * Complex.cosh w := by
    rw [Complex.cosh.eq_1]; ring
  rw [hEinv, b1, b2, b3, b4, b5]
  have c1 : (Complex.exp w * -E - Complex.exp (-w) * E) / (w - omegaZ k * I) =
      -E * (2 * Complex.cosh w) / (w - omegaZ k * I) := by rw [← hcosh]; congr 1; ring
  have c2 : (Complex.exp (-w) * -E - Complex.exp w * E) / (-w - omegaZ k * I) =
      E * (2 * Complex.cosh w) / (w + omegaZ k * I) := by
    rw [← hcosh, div_eq_div_iff h2' h2]; ring
  rw [c1, c2, coefZ, ← hEdef]
  have h5 : (2 * Complex.cosh w) ≠ 0 := mul_ne_zero two_ne_zero hc
  have c3 : (2 * Complex.cosh w)⁻¹ * (-E * (2 * Complex.cosh w) / (w - omegaZ k * I) +
      E * (2 * Complex.cosh w) / (w + omegaZ k * I)) =
      E * (1 / (w + omegaZ k * I) - 1 / (w - omegaZ k * I)) := by
    field_simp; ring
  have c4 : (-E - E) / (-(omegaZ k : ℂ) * I) = -2 * I * E / omegaZ k := by
    rw [div_eq_div_iff h3 hω]
    linear_combination (-2 * E * omegaZ k) * Complex.I_sq
  have c5 : 1 / (w + omegaZ k * I) - 1 / (w - omegaZ k * I) =
      -2 * omegaZ k * I / (w ^ 2 + (omegaZ k : ℂ) ^ 2) := by
    have e0 : (w + omegaZ k * I) * (w - omegaZ k * I) = w ^ 2 + (omegaZ k : ℂ) ^ 2 := by
      rw [← hprod]; ring
    rw [div_sub_div _ _ h2 h1, e0]; congr 1; ring
  rw [c3, c4, c5]
  field_simp
  ring

instance fact_two : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩

theorem per_continuous (w : ℂ) : Continuous (per w) := by unfold per; fun_prop

/-- The function on the circle of length `2`. -/
noncomputable def perC (hc : Complex.cosh w ≠ 0) : C(AddCircle (2 : ℝ), ℂ) where
  toFun := AddCircle.liftIco 2 (-1) (per w)
  continuous_toFun := by
    refine AddCircle.liftIco_continuous ?_ (per_continuous w).continuousOn
    have h1 : per w (-1) = 0 := by
      simp [per, div_self hc]
    have h2 : per w (-1 + 2) = 0 := by
      norm_num [per, div_self hc]
    rw [h1, h2]

theorem fourierCoeff_perC (hc : Complex.cosh w ≠ 0) (k : ℤ)
    (hk : w ^ 2 + (omegaZ k : ℂ) ^ 2 ≠ 0) : fourierCoeff (perC hc) k = coefZ w k := by
  change fourierCoeff (AddCircle.liftIco 2 (-1) (per w)) k = _
  rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
  have h1 := integral_per hc k hk
  have h2 : ∀ y : ℝ, (fourier (-k) (y : AddCircle ((-1 : ℝ) + 2 - -1)) : ℂ) • per w y =
      (1 - Complex.cosh (y * w) / Complex.cosh w) * Complex.exp (-(omegaZ k : ℂ) * I * y) :=
    fun y ↦ by
    rw [fourier_coe_apply, per, smul_eq_mul, mul_left_comm, ← Complex.exp_add]
    congr 2
    unfold omegaZ
    push_cast
    ring
  simp only [h2]
  rw [show (-1 : ℝ) + 2 = 1 by norm_num, h1, Complex.real_smul]
  push_cast; ring

theorem summable_coefZ (w : ℂ) : Summable (coefZ w) := by
  have hs : Summable fun k : ℤ ↦ (2 * ‖w‖ ^ 2) * (1 / (k : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow.2 one_lt_two).mul_left _
  refine Summable.of_norm_bounded_eventually hs ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ‖w‖ ^ 2 + 1)
  have hfin : {k : ℤ | |k| ≤ M}.Finite := (Set.finite_Icc (-(M : ℤ)) M).subset fun k hk ↦
    abs_le.1 hk
  filter_upwards [hfin.compl_mem_cofinite] with k hk
  have hk1 : (M : ℝ) < |(k : ℝ)| := by
    have : (M : ℤ) < |k| := not_le.1 hk
    exact_mod_cast this
  have hw0 := sq_nonneg ‖w‖
  have hk2 : 1 < |(k : ℝ)| := by linarith
  have hω : |(k : ℝ)| ≤ |omegaZ k| := by
    rw [omegaZ, abs_mul, abs_of_pos Real.pi_pos]
    have h1 : |(k : ℝ)| - 1 / 2 ≤ |(k : ℝ) + 1 / 2| := by
      have := abs_sub_abs_le_abs_sub (k : ℝ) (-(1 / 2))
      rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sub_neg_eq_add] at this
      exact this
    nlinarith [Real.pi_gt_three]
  have hsq : (k : ℝ) ^ 2 ≤ omegaZ k ^ 2 := sq_le_sq.2 hω
  have hkk : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
  have hn : ‖Complex.exp (omegaZ k * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hden : (k : ℝ) ^ 2 / 2 ≤ ‖w ^ 2 + (omegaZ k : ℂ) ^ 2‖ := by
    have h1 := norm_sub_le (w ^ 2 + (omegaZ k : ℂ) ^ 2) (w ^ 2)
    rw [add_sub_cancel_left, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    linarith
  have hk0 : 0 < (k : ℝ) ^ 2 := by linarith
  rw [coefZ, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, hn, one_mul,
    norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖w‖ ^ 2 / (|omegaZ k| * ‖w ^ 2 + (omegaZ k : ℂ) ^ 2‖)
      ≤ ‖w‖ ^ 2 / (1 * ((k : ℝ) ^ 2 / 2)) := by
        gcongr
        linarith
    _ = _ := by field_simp

/-- **The partial fraction series of Example 5.1.** -/
theorem hasSum_F51 {x : ℝ} (hx : |x| ≤ 1) {z : ℂ} (hz : z ≠ 0) (hp : ∀ n, z ≠ pole n) :
    HasSum (fun n ↦ (coeff51 x n : ℂ) / (z - pole n)) (F51 x z - 1 / z) := by
  set w := csqrt z
  have hw : w ^ 2 = z := csqrt_sq z
  have hc : Complex.cosh w ≠ 0 := fun h ↦ by
    obtain ⟨n, hn⟩ := (cosh_sqrt_eq_zero_iff z).1 h
    exact hp n hn
  have hdenN : ∀ n : ℕ, z + (omega n : ℂ) ^ 2 ≠ 0 := fun n h ↦ hp n (by
    rw [pole]; push_cast; linear_combination h)
  rcases eq_or_lt_of_le hx with hx1 | hx1
  · -- at `x = ±1` all residues are `0`
    have h1 : ∀ n, coeff51 x n = 0 := fun n ↦ by
      rw [coeff51_eq]
      have : Real.cos (omega n * x) = 0 := by
        rw [← Real.cos_abs, abs_mul, hx1, mul_one, Real.cos_abs, cos_omega]
      rw [this, mul_zero]
    have h2 : F51 x z = 1 / z := by
      have h3 : Complex.cosh (x * w) = Complex.cosh w := by
        rcases (abs_eq zero_le_one).1 hx1 with rfl | rfl <;> simp
      rw [F51, show csqrt z = w from rfl, h3]; field_simp
    rw [h2, sub_self]
    simpa only [h1, Complex.ofReal_zero, zero_div] using hasSum_zero
  have hZ : ∀ k : ℤ, w ^ 2 + (omegaZ k : ℂ) ^ 2 ≠ 0 := fun k ↦ by
    rw [hw]
    rcases k with n | n
    · rw [Int.ofNat_eq_natCast, omegaZ_nat]; exact hdenN n
    · rw [Int.negSucc_eq, omegaZ_neg]; push_cast; rw [neg_sq]; exact hdenN n
  have hsum : Summable (fourierCoeff (perC hc)) :=
    (summable_coefZ w).congr fun k ↦ (fourierCoeff_perC hc k (hZ k)).symm
  have h1 := has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle (2 : ℝ))
  have hxI : x ∈ Ico (-1 : ℝ) (-1 + 2) := by
    have := abs_lt.1 hx1; exact ⟨this.1.le, by linarith⟩
  have h2 : perC hc (x : AddCircle (2 : ℝ)) = per w x :=
    AddCircle.liftIco_coe_apply (f := per w) hxI
  rw [h2] at h1
  have h3 := h1.mul_right (Complex.exp ((Real.pi / 2 * x : ℝ) * I))
  have h4 : per w x * Complex.exp ((Real.pi / 2 * x : ℝ) * I) =
      1 - Complex.cosh (x * w) / Complex.cosh w := by
    rw [per, mul_assoc, ← Complex.exp_add]; simp
  have h5 : ∀ k : ℤ, fourierCoeff (perC hc) k • (fourier k (x : AddCircle (2 : ℝ)) : ℂ) *
      Complex.exp ((Real.pi / 2 * x : ℝ) * I) = coefZ w k * Complex.exp (omegaZ k * x * I) :=
    fun k ↦ by
    rw [fourierCoeff_perC hc k (hZ k), fourier_coe_apply, smul_eq_mul, mul_assoc,
      ← Complex.exp_add]
    congr 2
    unfold omegaZ; push_cast; ring
  rw [h4] at h3
  simp only [h5] at h3
  have h6 := h3.nat_add_neg_add_one
  have h7 := h6.mul_left (-(1 / z))
  have h8 : -(1 / z) * (1 - Complex.cosh (x * w) / Complex.cosh w) = F51 x z - 1 / z := by
    rw [F51, show csqrt z = w from rfl]; field_simp; ring
  rw [h8] at h7
  refine h7.congr_fun fun n ↦ ?_
  have hω : (omega n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (omega_pos n).ne'
  have g1 : coefZ w n = (-1) ^ n * z / (omega n * (z + omega n ^ 2)) := by
    rw [coefZ, omegaZ_nat, exp_omega, hw]
    congr 1
    linear_combination (-(-1) ^ n * z) * Complex.I_sq
  have g2 : coefZ w (-(n + 1)) = (-1) ^ n * z / (omega n * (z + omega n ^ 2)) := by
    have e1 : Complex.exp (((-omega n : ℝ) : ℂ) * I) = -((-1) ^ n * I) := by
      rw [← exp_omega]
      have h4 : Complex.exp (((-omega n : ℝ) : ℂ) * I) * Complex.exp (omega n * I) = 1 := by
        rw [← Complex.exp_add]; push_cast; simp
      have hE := exp_omegaZ n
      rw [omegaZ_nat] at hE
      refine mul_right_cancel₀ (Complex.exp_ne_zero (omega n * I)) ?_
      rw [h4]; linear_combination hE
    rw [coefZ, omegaZ_neg, e1, hw]
    push_cast
    rw [neg_sq, neg_mul (omega n : ℂ), div_neg, ← neg_div]
    congr 1
    linear_combination (-(-1) ^ n * z) * Complex.I_sq
  have g3 : Complex.exp (omegaZ n * x * I) + Complex.exp (omegaZ (-(n + 1)) * x * I) =
      2 * (Real.cos (omega n * x) : ℂ) := by
    rw [omegaZ_nat, omegaZ_neg, Complex.ofReal_cos, Complex.two_cos]
    push_cast
    congr 2; ring
  rw [g1, g2, ← mul_add, g3, coeff51_eq, pole]
  have := hdenN n
  have h9 : z - ((-omega n ^ 2 : ℝ) : ℂ) = z + (omega n : ℂ) ^ 2 := by push_cast; ring
  rw [h9]
  push_cast
  field_simp

end ErgodicLaplace
