/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Mathlib
import ErgodicPSW.Decomposition

/-!
# Example 5.1, second part: the poles and residues of `cosh (x √z) / (z cosh √z)`

We number the poles from `0`: `pole n = -((n + 1/2) π)²`. The paper numbers them from `1` in the
series, so that `n` there is `n + 1` here.

## Main statements

* `cosh_sqrt_eq_zero_iff`: the zeros of `cosh √z` are the numbers `pole n`.
* `residue_zero`, `residue_pole`: `e_z(t, 0) F(z)` has the residue `1` at `z = 0` and
  `4 (-1) ^ n / (π (2 n - 1)) e_p(t, 0) cos ((n - 1/2) π x)` at the other poles `p`.
* `continuousAt_deltaExp`: `e_z(t, 0)` is continuous in `z`, as needed for the residues.
-/

open Set Filter Topology

open Complex (I)

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW

/-- The principal square root. -/
noncomputable def csqrt (z : ℂ) : ℂ := z ^ (((2 : ℕ) : ℂ)⁻¹)

theorem csqrt_sq (z : ℂ) : csqrt z ^ 2 = z := Complex.cpow_nat_inv_pow z two_ne_zero

/-- The transform `F(z) = cosh (x √z) / (z cosh √z)` of Example 5.1. -/
noncomputable def F51 (x : ℝ) (z : ℂ) : ℂ :=
  Complex.cosh (x * csqrt z) / (z * Complex.cosh (csqrt z))

/-- `cosh (x √z)` does not depend on the choice of the root. -/
theorem cosh_csqrt (x : ℂ) {z w : ℂ} (h : w ^ 2 = z) :
    Complex.cosh (x * csqrt z) = Complex.cosh (x * w) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((csqrt_sq z).trans h.symm) with h1 | h1
  · rw [h1]
  · rw [h1, mul_neg, Complex.cosh_neg]

theorem cosh_csqrt_one {z w : ℂ} (h : w ^ 2 = z) :
    Complex.cosh (csqrt z) = Complex.cosh w := by simpa using cosh_csqrt 1 h

/-- `(n + 1/2) π`. -/
noncomputable def omega (n : ℕ) : ℝ := (n + 1 / 2) * Real.pi

/-- The pole `-((n + 1/2) π)²`. -/
noncomputable def pole (n : ℕ) : ℝ := -omega n ^ 2

theorem omega_pos (n : ℕ) : 0 < omega n := by unfold omega; have := Real.pi_pos; positivity

theorem pole_neg (n : ℕ) : pole n < 0 := neg_neg_of_pos (pow_pos (omega_pos n) 2)

theorem cos_omega (n : ℕ) : Real.cos (omega n) = 0 :=
  Real.cos_eq_zero_iff.2 ⟨n, by unfold omega; push_cast; ring⟩

theorem sin_omega (n : ℕ) : Real.sin (omega n) = (-1) ^ n := by
  have : omega n = Real.pi / 2 + n * Real.pi := by unfold omega; ring
  rw [this, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]

/-- The zeros of `cosh √z`. -/
theorem cosh_sqrt_eq_zero_iff (z : ℂ) : Complex.cosh (csqrt z) = 0 ↔ ∃ n : ℕ, z = pole n := by
  constructor
  · intro h
    rw [← Complex.cos_mul_I, Complex.cos_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    have h1 : z = -((2 * k + 1) * Real.pi / 2 : ℂ) ^ 2 := by
      rw [← hk, mul_pow, csqrt_sq, Complex.I_sq]; ring
    rcases k with n | n
    · refine ⟨n, ?_⟩
      rw [h1, pole, omega, Int.ofNat_eq_natCast]; push_cast; ring
    · refine ⟨n, ?_⟩
      rw [h1, pole, omega, Int.cast_negSucc]; push_cast; ring
  · rintro ⟨n, rfl⟩
    rw [cosh_csqrt_one (w := omega n * I) (by rw [mul_pow, Complex.I_sq, pole]; push_cast; ring),
      Complex.cosh_mul_I, ← Complex.ofReal_cos, cos_omega, Complex.ofReal_zero]

/-- The coefficient `4 (-1) ^ n cos ((n - 1/2) π x) / (π (2 n - 1))` of the paper, with `n + 1` in
place of `n`. -/
noncomputable def coeff51 (x : ℝ) (n : ℕ) : ℝ :=
  4 * (-1) ^ (n + 1) / (Real.pi * (2 * (n + 1) - 1)) *
    Real.cos (((n + 1 : ℝ) - 1 / 2) * Real.pi * x)

theorem coeff51_eq (x : ℝ) (n : ℕ) :
    coeff51 x n = -(2 * (-1) ^ n / omega n) * Real.cos (omega n * x) := by
  have h1 : (n + 1 / 2 : ℝ) ≠ 0 := by positivity
  have h2 : (2 * (n + 1) - 1 : ℝ) ≠ 0 := by
    have : (2 * (n + 1) - 1 : ℝ) = 2 * (n + 1 / 2) := by ring
    rw [this]; positivity
  have h3 := Real.pi_ne_zero
  have h4 : ((n + 1 : ℝ) - 1 / 2) * Real.pi * x = omega n * x := by unfold omega; ring
  rw [coeff51, h4]
  congr 1
  unfold omega
  rw [pow_succ]
  field_simp
  ring

/-- The residue of `E(z) F(z)` at `z = 0`. -/
theorem residue_zero (x : ℝ) {E : ℂ → ℂ} (hE : ContinuousAt E 0) :
    Tendsto (fun z ↦ (z - 0) * (E z * F51 x z)) (𝓝[≠] 0) (𝓝 (E 0)) := by
  have hs : Tendsto csqrt (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : ∀ z, ‖csqrt z‖ = √‖z‖ := fun z ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (csqrt z)), ← norm_pow, csqrt_sq]
    simp only [h1]
    have := (Real.continuous_sqrt.comp continuous_norm).tendsto (0 : ℂ)
    rw [Function.comp_apply, norm_zero, Real.sqrt_zero] at this
    exact this
  have h1 : Tendsto (fun z ↦ E z * (Complex.cosh (x * csqrt z) / Complex.cosh (csqrt z))) (𝓝 0)
      (𝓝 (E 0 * (Complex.cosh (x * 0) / Complex.cosh 0))) :=
    hE.tendsto.mul (((Complex.continuous_cosh.tendsto _).comp (hs.const_mul _)).div
      ((Complex.continuous_cosh.tendsto _).comp hs) (by simp))
  rw [mul_zero, Complex.cosh_zero, div_one, mul_one] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz : z ≠ 0 := hz
  rw [F51, sub_zero, div_mul_eq_div_div_swap]
  field_simp

/-- The residue of `E(z) F(z)` at the other poles. -/
theorem residue_pole (x : ℝ) (n : ℕ) {E : ℂ → ℂ} (hE : ContinuousAt E (pole n)) :
    Tendsto (fun z ↦ (z - pole n) * (E z * F51 x z)) (𝓝[≠] (pole n : ℂ))
      (𝓝 (coeff51 x n * E (pole n))) := by
  have hω := omega_pos n
  have hω' : (omega n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω.ne'
  -- a holomorphic root near the pole
  set r : ℂ → ℂ := fun z ↦ I * csqrt (-z)
  have hr2 : ∀ z, r z ^ 2 = z := fun z ↦ by
    simp only [r]; rw [mul_pow, csqrt_sq, Complex.I_sq]; ring
  have hslit : -(pole n : ℂ) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_neg]; exact Complex.ofReal_mem_slitPlane.2 (neg_pos.2 (pole_neg n))
  have hrp : r (pole n) = I * omega n := by
    have h1 : csqrt (-(pole n : ℂ)) = omega n := by
      have h2 : -(pole n : ℂ) = ((omega n ^ 2 : ℝ) : ℂ) := by rw [pole]; push_cast; ring
      have h3 : (((2 : ℕ) : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [csqrt, h2, h3, ← Complex.ofReal_cpow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hω.le]
      norm_num
    simp only [r]; rw [h1]
  obtain ⟨r', hr'⟩ : ∃ r', HasDerivAt r r' (pole n : ℂ) := by
    have h1 : DifferentiableAt ℂ r (pole n : ℂ) := by
      have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ (-z) ^ (((2 : ℕ) : ℂ)⁻¹)) (pole n : ℂ) :=
        DifferentiableAt.cpow_const (f := fun z : ℂ ↦ -z) (by fun_prop) hslit
      exact h2.const_mul I
    exact ⟨_, h1.hasDerivAt⟩
  have hr'v : 2 * (I * omega n) * r' = 1 := by
    have h1 := hr'.pow 2
    have h2 : (fun z ↦ r z ^ 2) = id := funext hr2
    rw [show r ^ 2 = fun z ↦ r z ^ 2 from rfl, h2] at h1
    have h3 := h1.unique (hasDerivAt_id _)
    rw [hrp] at h3
    simpa using h3
  have hcosh := (Complex.hasDerivAt_cosh (r (pole n))).comp _ hr'
  have hsinh : Complex.sinh (r (pole n)) = I * (-1) ^ n := by
    rw [hrp, mul_comm I (omega n : ℂ), Complex.sinh_mul_I, ← Complex.ofReal_sin, sin_omega]
    push_cast; ring
  rw [hsinh] at hcosh
  have hzero : Complex.cosh (r (pole n)) = 0 := by
    rw [hrp, mul_comm, Complex.cosh_mul_I, ← Complex.ofReal_cos, cos_omega, Complex.ofReal_zero]
  have hslope := hcosh.tendsto_slope
  have hd : I * (-1) ^ n * r' ≠ 0 := by
    have : r' ≠ 0 := fun h ↦ by rw [h, mul_zero] at hr'v; exact zero_ne_one hr'v
    simp [this]
  have hpole : (pole n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pole_neg n).ne
  have h1 : Tendsto (fun z ↦ E z * Complex.cosh (x * r z)) (𝓝[≠] (pole n : ℂ))
      (𝓝 (E (pole n) * Complex.cosh (x * r (pole n)))) :=
    (hE.mul ((Complex.continuous_cosh.continuousAt).comp_of_eq
      (continuousAt_const.mul hr'.continuousAt) rfl)).tendsto.mono_left nhdsWithin_le_nhds
  have h2 := h1.div ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hslope) (mul_ne_zero hpole hd)
  have hval : E (pole n) * Complex.cosh (x * r (pole n)) / ((pole n : ℂ) * (I * (-1) ^ n * r')) =
      coeff51 x n * E (pole n) := by
    have e1 : Complex.cosh (x * r (pole n)) = Real.cos (omega n * x) := by
      rw [hrp, show (x : ℂ) * (I * omega n) = ((omega n * x : ℝ) : ℂ) * I by push_cast; ring,
        Complex.cosh_mul_I, Complex.ofReal_cos]
    have e2 : r' = (2 * (I * omega n))⁻¹ := by
      exact eq_inv_of_mul_eq_one_right hr'v
    have e3 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    have e4 : ((-1 : ℂ) ^ n) ≠ 0 := by simp
    rw [e1, e2, coeff51_eq, pole]
    push_cast
    field_simp
    linear_combination (E (-(omega n : ℂ) ^ 2) * Complex.cos (omega n * x)) * e3
  rw [← hval]
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz : z - pole n ≠ 0 := sub_ne_zero.2 hz
  rw [Pi.div_apply, _root_.slope_def_field, Function.comp_apply, Function.comp_apply, hzero, sub_zero, F51,
    cosh_csqrt _ (hr2 z), cosh_csqrt_one (hr2 z), id]
  field_simp

/-! ### Continuity of the exponential function in `z` -/

variable {T : TimeScale}

/-- On a dense block, `e_z(u, 0) = exp ((u - tₙ) z) e_z(tₙ, 0)`. -/
theorem deltaExp_dense (D : Decomposition T) (hT0 : (0 : ℝ) ∈ T) {n : ℕ} {u : ℝ} (z : ℂ)
    (hs : D.star n = true) (hu : u ∈ T) (h1 : D.t n ≤ u) (h2 : u ≤ D.t (n + 1)) :
    T.deltaExp (fun _ ↦ z) u 0 =
      Complex.exp (((u - D.t n : ℝ) : ℂ) * z) * T.deltaExp (fun _ ↦ z) (D.t n) 0 := by
  rw [← T.deltaExp_mul_deltaExp (isRdContinuous_const T z) hu (D.mem n) hT0]
  congr 1
  unfold TimeScale.deltaExp
  congr 1
  rw [T.deltaIntegral_of_le _ h1]
  have : ∫ v in Ico (D.t n) u, TimeScale.cylinder (T.μ v) z ∂T.deltaMeasure =
      ∫ _v in Ico (D.t n) u, z ∂T.deltaMeasure := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun v hv ↦ ?_
    have := (T.mu_eq_zero_iff v).2 (D.sigma_dense hs hv.1 (hv.2.trans_le h2))
    simp [TimeScale.cylinder, this]
  rw [this, ← T.deltaIntegral_of_le _ h1, T.deltaIntegral_const (D.mem n) hu, Complex.real_smul]

theorem continuousAt_exp_mul {f : ℂ → ℂ} {p : ℂ} (hf : ContinuousAt f p) (a : ℝ) :
    ContinuousAt (fun z ↦ Complex.exp ((a : ℂ) * z) * f z) p :=
  (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul hf

theorem continuousAt_factor_mul {f : ℂ → ℂ} {p : ℂ} (hf : ContinuousAt f p) (a : ℝ) :
    ContinuousAt (fun z ↦ (1 + a • z) * f z) p :=
  (continuous_const.add (continuous_id.const_smul a)).continuousAt.mul hf

/-- `e_z(t, 0)` is continuous in `z` near a regressive point, if the points near it are regressive.
This is so for all time scales with finitely many graininesses. -/
theorem continuousAt_deltaExp (D : Decomposition T) (h0 : D.t 0 = 0) {p : ℂ}
    (hreg : ∀ᶠ z in 𝓝 p, T.IsRegressive (fun _ ↦ z)) {t : ℝ} (ht : t ∈ T) (ht0 : 0 ≤ t) :
    ContinuousAt (fun z ↦ T.deltaExp (fun _ ↦ z) t 0) p := by
  have hT0 : (0 : ℝ) ∈ T := h0 ▸ D.mem 0
  have key : ∀ n, ContinuousAt (fun z ↦ T.deltaExp (fun _ ↦ z) (D.t n) 0) p := by
    intro n
    induction n with
    | zero => simp only [h0, TimeScale.deltaExp_self]; exact continuousAt_const
    | succ n ih =>
      cases hs : D.star n
      · refine (continuousAt_factor_mul ih (T.μ (D.t n))).congr_of_eventuallyEq ?_
        filter_upwards [hreg] with z hz
        rw [← D.jump n hs, T.deltaExp_sigma hz (D.mem n) hT0]
      · refine (continuousAt_exp_mul ih (D.t (n + 1) - D.t n)).congr_of_eventuallyEq ?_
        exact Eventually.of_forall fun z ↦
          deltaExp_dense D hT0 z hs (D.mem _) (D.lt_succ n).le le_rfl
  obtain ⟨n, h1, h2⟩ := D.exists_block (h0.trans_le ht0)
  cases hs : D.star n
  · rw [D.eq_of_jump hs ht h1 h2]; exact key n
  · refine (continuousAt_exp_mul (key n) (t - D.t n)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun z ↦ deltaExp_dense D hT0 z hs ht h1 h2.le

end ErgodicLaplace
