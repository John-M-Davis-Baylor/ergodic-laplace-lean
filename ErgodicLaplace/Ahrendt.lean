/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Section5Details
import ErgodicLaplace.Example32

/-!
# Example 5.1: comparison with Ahrendt's conditions

Ahrendt assumes that `F` is holomorphic on `Re z > α` and that
`|F(γ ⊕ iy)| |e_{iy}(t, 0)| ≤ M / y ^ k` with `k > 1` for large `y`, where `⊕` is the circle plus of
the time scale. The paper says that the conditions of Theorem 5.2 are weaker. They are not
comparable in general.

## Main statements

* `ahrendt_not_admissible`: the function `GA(z) = e^{-√z}/(1 - e^{-(z + 1)})` satisfies Ahrendt's
  conditions for every `γ > 0`, on every time scale with finitely many extended graininesses, but
  it is not holomorphic on `Re_m(z) ≥ c` for any `c ≥ 0`: the poles `-1 + 2πik` with large `k` are
  in
  this region. So Theorem 5.2 does not apply to it.
* `ahrendt_converse`: on `hℤ` Theorem 5.2 applies to `F(z) = 1/z²`, but Ahrendt's order condition
  fails for every `γ > 0`.
* `theorem_5_2_pab`: on `P_{a,b}` no order condition is needed (for discrete regular time scales see
  `theorem_5_2_discrete`).
-/

open Set Filter Topology MeasureTheory

open Complex (I)

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW
open BPCh3 (IsT0 HasLaplace laplaceKernel)

variable {T : TimeScale}

/-- `γ ⊕ iy = γ + iy + μ(t) γ iy`, at the point `t`. -/
noncomputable def oplusI (T : TimeScale) (γ y t : ℝ) : ℂ := γ + y * I + T.μ t * γ * (y * I)

/-- **Ahrendt's order condition** for the abscissa `γ`. The constants may depend on `t`. -/
def AhrendtBound (T : TimeScale) (F : ℂ → ℂ) (γ : ℝ) : Prop :=
  ∀ t ∈ T, 0 ≤ t → ∃ M k y₀ : ℝ, 0 < M ∧ 1 < k ∧ 0 < y₀ ∧ ∀ y ≥ y₀,
    ‖F (oplusI T γ y t)‖ * ‖T.deltaExp (fun _ ↦ (y * I : ℂ)) t 0‖ ≤ M / y ^ k

/-! ### A function with infinitely many poles -/

/-- `GA(z) = e^{-√z}/(1 - e^{-(z + 1)})`. -/
noncomputable def GA (z : ℂ) : ℂ := Complex.exp (-csqrt z) / (1 - Complex.exp (-(z + 1)))

theorem csqrt_re_ge {z : ℂ} (hz : 0 ≤ z.re) : √(‖z‖ / 2) ≤ (csqrt z).re := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp [csqrt]
  have h1 : 0 ≤ (csqrt z).re := by
    rw [csqrt, Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have h2 : (Complex.log z * (((2 : ℕ) : ℂ)⁻¹)).im = z.arg / 2 := by
      rw [show (((2 : ℕ) : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.im_mul_ofReal,
        Complex.log_im]
      ring
    rw [h2]
    have := Complex.neg_pi_lt_arg z
    have := Complex.arg_le_pi z
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have h2 := congrArg Complex.re (csqrt_sq z)
  have h3 : ‖csqrt z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, csqrt_sq]
  rw [Complex.sq_norm, Complex.normSq_apply] at h3
  rw [sq, Complex.mul_re] at h2
  refine Real.sqrt_le_iff.2 ⟨h1, ?_⟩
  nlinarith

/-- On the right half plane `GA` decreases faster than every power. -/
theorem norm_GA_le {z : ℂ} (hz : 0 ≤ z.re) :
    ‖GA z‖ ≤ (1 - Real.exp (-1))⁻¹ * Real.exp (-√(‖z‖ / 2)) := by
  have h1 : 0 < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have h2 : 1 - Real.exp (-1) ≤ ‖1 - Complex.exp (-(z + 1))‖ := by
    have h3 := norm_sub_norm_le (1 : ℂ) (Complex.exp (-(z + 1)))
    rw [norm_one, Complex.norm_exp] at h3
    have h4 : Real.exp (-(z + 1)).re ≤ Real.exp (-1) :=
      Real.exp_le_exp.2 (by simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; linarith)
    linarith
  rw [GA, norm_div, Complex.norm_exp, div_eq_inv_mul]
  have h5 : (-csqrt z).re ≤ -√(‖z‖ / 2) := by
    rw [Complex.neg_re]; exact neg_le_neg (csqrt_re_ge hz)
  gcongr

theorem analyticAt_csqrt {z : ℂ} (hz : z ∈ Complex.slitPlane) : AnalyticAt ℂ csqrt z :=
  analyticAt_id.cpow analyticAt_const hz

/-- `GA` is holomorphic on `Re z > 0`. -/
theorem analyticAt_GA {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ GA z := by
  have h1 : AnalyticAt ℂ (fun z ↦ Complex.exp (-csqrt z)) z :=
    (analyticAt_csqrt (Or.inl hz)).neg.cexp
  refine h1.div (by fun_prop) fun h ↦ ?_
  have h2 := congrArg norm (sub_eq_zero.1 h)
  rw [norm_one, Complex.norm_exp] at h2
  refine h2.not_gt (Real.exp_lt_one_iff.2 ?_)
  simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; linarith

/-- The poles `-1 + 2πik` of `GA`, `k ≥ 1`. -/
theorem not_analyticAt_GA {k : ℕ} (hk : 0 < k) :
    ¬AnalyticAt ℂ GA (((-1 : ℝ) : ℂ) + (2 * Real.pi * k : ℝ) * I) := by
  intro h
  set p : ℂ := ((-1 : ℝ) : ℂ) + (2 * Real.pi * k : ℝ) * I
  have hp : p ∈ Complex.slitPlane := Or.inr (by
    have : (0 : ℝ) < 2 * Real.pi * k := by positivity
    rw [im_add]; exact this.ne')
  have hl : Tendsto (fun ε : ℝ ↦ p + ε) (𝓝[>] 0) (𝓝 p) := by
    have : Continuous fun ε : ℝ ↦ p + (ε : ℂ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hexp : ∀ ε : ℝ, Complex.exp (-(p + ε + 1)) = Real.exp (-ε) := fun ε ↦ by
    have h1 : -(p + ε + 1) = ((-ε : ℝ) : ℂ) + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
      simp only [p]; push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.ofReal_exp]
  have h1 : Tendsto (fun ε : ℝ ↦ GA (p + ε) * (1 - Complex.exp (-(p + ε + 1)))) (𝓝[>] 0)
      (𝓝 (GA p * (1 - Complex.exp (-(p + 1))))) := by
    refine (h.continuousAt.tendsto.comp hl).mul (((?_ : Continuous fun w : ℂ ↦
      1 - Complex.exp (-(w + 1))).tendsto p).comp hl)
    fun_prop
  have h2 : Tendsto (fun ε : ℝ ↦ Complex.exp (-csqrt (p + ε))) (𝓝[>] 0)
      (𝓝 (Complex.exp (-csqrt p))) :=
    ((analyticAt_csqrt hp).neg.cexp.continuousAt.tendsto).comp hl
  have h3 : GA p * (1 - Complex.exp (-(p + 1))) = Complex.exp (-csqrt p) := by
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h4 : 1 - Complex.exp (-(p + ε + 1)) ≠ 0 := by
      rw [hexp, sub_ne_zero]
      have : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hε)
      exact_mod_cast this.ne'
    rw [GA, div_mul_cancel₀ _ h4]
  have h5 := hexp 0
  rw [Complex.ofReal_zero, add_zero, neg_zero, Real.exp_zero, Complex.ofReal_one] at h5
  rw [h5, sub_self, mul_zero] at h3
  exact Complex.exp_ne_zero _ h3.symm

/-- For fixed `t` the exponential function `e_{iy}(t, 0)` grows at most like a power of `|y|`. -/
theorem exists_norm_expI_le (D : Decomposition T) (h0 : D.t 0 = 0) {S : ℝ} (hS : ∀ n, D.s n ≤ S)
    {t : ℝ} (ht : t ∈ T) (ht0 : 0 ≤ t) :
    ∃ n : ℕ, ∀ y : ℝ, ‖T.deltaExp (fun _ ↦ (y * I : ℂ)) t 0‖ ≤ (1 + S * |y|) ^ n := by
  have hT0 : (0 : ℝ) ∈ T := h0 ▸ D.mem 0
  have hS0 : 0 < S := (D.s_pos 0).trans_le (hS 0)
  have hdense : ∀ (y r : ℝ), ‖Complex.exp ((r : ℂ) * (y * I))‖ = 1 := fun y r ↦ by
    rw [Complex.norm_exp]; simp
  have key : ∀ (n : ℕ) (y : ℝ),
      ‖T.deltaExp (fun _ ↦ (y * I : ℂ)) (D.t n) 0‖ ≤ (1 + S * |y|) ^ n := by
    intro n y
    induction n with
    | zero => rw [h0, T.deltaExp_self]; simp
    | succ n ih =>
      have h1 : 1 ≤ 1 + S * |y| := by have := mul_nonneg hS0.le (abs_nonneg y); linarith
      cases hs : D.star n
      · have hne : 1 + (D.s n : ℂ) * (y * I) ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this
        have hcyl := T.isRdContinuous_cylinder (isRdContinuous_const T (y * I : ℂ))
        have h2 : T.deltaExp (fun _ ↦ (y * I : ℂ)) (D.t (n + 1)) 0 =
            (1 + (D.s n : ℂ) * (y * I)) * T.deltaExp (fun _ ↦ (y * I : ℂ)) (D.t n) 0 :=
          deltaExp_jump D hT0 hs hne
        rw [h2, norm_mul, pow_succ']
        refine mul_le_mul ?_ ih (norm_nonneg _) (by linarith)
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (D.s_pos n).le, Real.norm_eq_abs]
        gcongr; exact hS n
      · rw [deltaExp_dense D hT0 _ hs (D.mem _) (D.lt_succ n).le le_rfl, norm_mul, hdense, one_mul]
        exact ih.trans (pow_le_pow_right₀ h1 n.le_succ)
  obtain ⟨n, h1, h2⟩ := D.exists_block (h0.trans_le ht0)
  refine ⟨n, fun y ↦ ?_⟩
  cases hs : D.star n
  · rw [D.eq_of_jump hs ht h1 h2]; exact key n y
  · rw [deltaExp_dense D hT0 _ hs ht h1 h2.le, norm_mul, hdense, one_mul]; exact key n y

/-- `GA` satisfies Ahrendt's order condition for every `γ > 0`. -/
theorem ahrendtBound_GA (D : Decomposition T) (h0 : D.t 0 = 0) {S : ℝ} (hS : ∀ n, D.s n ≤ S)
    {γ : ℝ} (hγ : 0 < γ) : AhrendtBound T GA γ := by
  intro t ht ht0
  have hS0 : 0 < S := (D.s_pos 0).trans_le (hS 0)
  have hC : 0 < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  obtain ⟨n, hn⟩ := exists_norm_expI_le D h0 hS ht ht0
  set N := 2 * (n + 2)
  refine ⟨(1 - Real.exp (-1))⁻¹ * ((1 + S) ^ n * (2 ^ (n + 2) * N.factorial)), 2, 1, by positivity,
    one_lt_two, one_pos, fun y hy ↦ ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hμ := T.mu_nonneg t
  have e1 : (oplusI T γ y t).re = γ := by simp [oplusI]
  have e2 : (oplusI T γ y t).im = y + T.μ t * γ * y := by simp [oplusI]
  have h1 : y ≤ ‖oplusI T γ y t‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [e2]
    have := mul_nonneg (mul_nonneg hμ hγ.le) hy0.le
    exact le_trans (by linarith) (le_abs_self _)
  have h2 := norm_GA_le (z := oplusI T γ y t) (by rw [e1]; exact hγ.le)
  have h3 : Real.exp (-√(‖oplusI T γ y t‖ / 2)) ≤ Real.exp (-√(y / 2)) := by gcongr
  have h4 := hn y
  rw [abs_of_pos hy0] at h4
  have h5 : (1 + S * y) ^ n ≤ ((1 + S) * y) ^ n := by gcongr; nlinarith
  set u := √(y / 2)
  have hu : y = 2 * u ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have h6 : u ^ N ≤ N.factorial * Real.exp u := by
    have := Real.pow_div_factorial_le_exp u hu0 N
    rwa [div_le_iff₀' (by positivity)] at this
  have h7 : y ^ (n + 2) ≤ 2 ^ (n + 2) * N.factorial * Real.exp u := by
    rw [hu, mul_pow, ← pow_mul, mul_assoc]; gcongr
  rw [Real.rpow_two, le_div_iff₀ (by positivity)]
  calc ‖GA (oplusI T γ y t)‖ * ‖T.deltaExp (fun _ ↦ (y * I : ℂ)) t 0‖ * y ^ 2
      ≤ (1 - Real.exp (-1))⁻¹ * Real.exp (-u) * ((1 + S) * y) ^ n * y ^ 2 := by
        gcongr
        · exact h2.trans (by gcongr)
        · exact h4.trans h5
    _ = (1 - Real.exp (-1))⁻¹ * (1 + S) ^ n * (Real.exp (-u) * y ^ (n + 2)) := by
        rw [mul_pow, pow_add]; ring
    _ ≤ (1 - Real.exp (-1))⁻¹ * (1 + S) ^ n *
          (Real.exp (-u) * (2 ^ (n + 2) * N.factorial * Real.exp u)) := by gcongr
    _ = _ := by
        have h8 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel,
          Real.exp_zero]
        linear_combination (1 - Real.exp (-1))⁻¹ * (1 + S) ^ n * 2 ^ (n + 2) * N.factorial * h8

/-- **Ahrendt's conditions do not imply those of Theorem 5.2.** The function `GA` is holomorphic on
`Re z > 0`, tends to `0` there and satisfies Ahrendt's order condition for every `γ > 0`. But it is
not holomorphic on `Re_m(z) ≥ c`, for every `c ≥ 0`. -/
theorem ahrendt_not_admissible {ι : Type*} [Fintype ι] {m : ι → ℝ × Bool} {l : ℕ → ι} {v : ι → ℝ}
    (D : Decomposition T) (h0 : D.t 0 = 0) (hl : ∀ n, D.g n = m (l n)) (hm : ∀ k, 0 < (m k).1)
    (hv : ∀ k, 0 < v k) [Nonempty (Scattered m)] :
    (∀ z : ℂ, 0 < z.re → AnalyticAt ℂ GA z) ∧
      (∀ ε > 0, ∃ R, ∀ z : ℂ, 0 < z.re → R ≤ ‖z‖ → ‖GA z‖ ≤ ε) ∧
      (∀ γ > 0, AhrendtBound T GA γ) ∧ ∀ c, ¬Admissible m v c GA := by
  refine ⟨fun z ↦ analyticAt_GA, fun ε hε ↦ ?_, fun γ hγ ↦ ahrendtBound_GA D h0
    (S := ∑ k, (m k).1) (fun n ↦ ?_) hγ, fun c hF ↦ ?_⟩
  · have h1 : Tendsto (fun r : ℝ ↦ (1 - Real.exp (-1))⁻¹ * Real.exp (-√(r / 2))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_id.atTop_div_const two_pos))).const_mul (1 - Real.exp (-1))⁻¹
      rwa [mul_zero] at this
    obtain ⟨R, hR⟩ := eventually_atTop.1 (h1.eventually_le_const hε)
    exact ⟨R, fun z hz hzR ↦ (norm_GA_le hz.le).trans (hR _ hzR)⟩
  · have h1 : D.s n = (m (l n)).1 := by rw [← hl n]; rfl
    rw [h1]
    exact Finset.single_le_sum (f := fun k ↦ (m k).1) (fun k _ ↦ (hm k).le) (Finset.mem_univ _)
  · obtain ⟨k, hk⟩ := exists_nat_gt (max (contour m v c (-1)) 0)
    have hk0 : (0 : ℝ) < k := (le_max_right _ _).trans_lt hk
    have h1 : contour m v c (-1) ≤ |2 * Real.pi * k| := by
      rw [abs_of_nonneg (by positivity)]
      have := Real.pi_gt_three
      have := (le_max_left _ _).trans_lt hk
      nlinarith
    exact not_analyticAt_GA (by exact_mod_cast hk0) (hF.analytic _ (growth_le_of_outside hm hv h1))

/-! ### A function that violates the order condition -/

/-- `hℤ ∩ [0, ∞)`. -/
noncomputable def hN {h : ℝ} (hh : 0 < h) : GrainSeq :=
  GrainSeq.ofLabels (fun _ : Unit ↦ h) (fun _ ↦ hh) fun _ ↦ ()

theorem growth_unit {h : ℝ} (z : ℂ) :
    growth (fun _ : Unit ↦ (h, false)) (fun _ ↦ ((1 : ℕ) : ℝ)) z = ‖1 + (h : ℂ) * z‖ := by
  simp [growth]

theorem hN_g {h : ℝ} (hh : 0 < h) (n : ℕ) : (hN hh).D.g n = (h, false) := by
  rw [GrainSeq.D_g]; rfl

theorem analyticAt_one_div_sq {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (fun z : ℂ ↦ 1 / z ^ 2) z :=
  AnalyticAt.div (f := fun _ : ℂ ↦ (1 : ℂ)) (g := fun z : ℂ ↦ z ^ 2) analyticAt_const (by fun_prop)
    (pow_ne_zero 2 hz)

theorem admissible_one_div_sq {h c : ℝ} (hh : 0 < h) (hc : 0 < c) :
    Admissible (fun _ : Unit ↦ (h, false)) (fun _ ↦ ((1 : ℕ) : ℝ)) c (fun z ↦ 1 / z ^ 2) where
  analytic z hz := by
    refine analyticAt_one_div_sq ?_
    rintro rfl
    rw [growth_unit, growth_unit, mul_zero, add_zero, norm_one,
      show (1 : ℂ) + (h : ℂ) * (c : ℂ) = ((1 + h * c : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hz
    have := mul_pos hh hc
    linarith
  vanishes ε hε := by
    refine ⟨max 1 (1 / ε), fun z _ hz ↦ ?_⟩
    have h1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have h2 : 1 / ε ≤ ‖z‖ := (le_max_right _ _).trans hz
    rw [div_le_iff₀ hε] at h2
    rw [norm_div, norm_one, norm_pow, div_le_iff₀ (by positivity)]
    nlinarith

/-- **The conditions of Theorem 5.2 do not imply Ahrendt's.** On `hℤ` and for every `c > 0` the
function `1/z²` satisfies the conditions of Theorem 5.2, and the theorem gives an inverse. But
Ahrendt's order condition fails for every `γ > 0`, already at `t = h`. -/
theorem ahrendt_converse {h : ℝ} (hh : 0 < h) :
    (∀ c > 0, Admissible (fun _ : Unit ↦ (h, false)) (fun _ ↦ ((1 : ℕ) : ℝ)) c
        (fun z ↦ 1 / z ^ 2) ∧
      ∀ s ∈ convRegion (hN hh).T c, Inverts (hN hh).T (bromwich (hN hh).T
        (contour (fun _ : Unit ↦ (h, false)) (fun _ ↦ ((1 : ℕ) : ℝ)) c) fun z ↦ 1 / z ^ 2)
          (fun z ↦ 1 / z ^ 2) s) ∧
      ∀ γ > 0, ¬AhrendtBound (hN hh).T (fun z ↦ 1 / z ^ 2) γ := by
  have hadm := fun c (hc : 0 < c) ↦ admissible_one_div_sq hh hc
  refine ⟨fun c hc ↦ ⟨hadm c hc, fun s hs ↦ ?_⟩, fun γ hγ hA ↦ ?_⟩
  · have hne : Nonempty (Scattered fun _ : Unit ↦ (h, false)) := ⟨⟨(), rfl⟩⟩
    have hcnt : ∀ k, cnt (fun _ : ℕ ↦ ()) 1 k = (fun _ : Unit ↦ 1) k := fun k ↦ by simp [cnt]
    have h1 := theorem_5_2_periodic (l := fun _ ↦ ()) (isT0_grainSeq _) (hN hh).D (grainSeq_zero _)
      (hN_g hh) (fun _ ↦ hh) one_pos (fun _ ↦ rfl) hcnt (fun _ ↦ one_pos) hc.le (hadm c hc)
      (weightedIntegrable_of_discrete (m := fun _ : Unit ↦ (h, false)) (fun _ ↦ rfl)
        (fun _ ↦ hh) (fun _ ↦ by norm_num) hc.le (hadm c hc) _)
    refine h1.1 s ?_
    rwa [periodic_region (m := fun _ : Unit ↦ (h, false)) (l := fun _ ↦ ())
      (isT0_grainSeq _) (hN hh).D (grainSeq_zero _)
      (hN_g hh) (fun _ ↦ hh) one_pos (fun _ ↦ rfl) hcnt (fun _ ↦ one_pos) hc.le] at hs
  · set D := (hN hh).D
    have h0 : D.t 0 = 0 := grainSeq_zero _
    have hT0 : (0 : ℝ) ∈ (hN hh).T := h0 ▸ D.mem 0
    have hs : ∀ n, D.s n = h ∧ D.star n = false := fun n ↦
      ⟨congrArg Prod.fst (hN_g hh n), congrArg Prod.snd (hN_g hh n)⟩
    obtain ⟨M, k, y₀, hM, hk, hy₀, hb⟩ := hA (D.t 1) (D.mem 1)
      (h0 ▸ (D.strictMono.monotone (Nat.zero_le 1)))
    have hμ : (hN hh).T.μ (D.t 1) = h := by rw [D.mu_jump (hs 1).2, (hs 1).1]
    set Q := 2 + h * γ
    have hQ : 0 < Q := by positivity
    have hlim := tendsto_rpow_atTop (show 0 < k - 1 by linarith)
    obtain ⟨y, h1, h2, h3⟩ := ((hlim.eventually_gt_atTop (M * Q ^ 2 / h)).and
      ((eventually_ge_atTop y₀).and (eventually_ge_atTop γ))).exists
    have hy : 0 < y := hγ.trans_le h3
    have h4 := hb y h2
    have e1 : ‖(hN hh).T.deltaExp (fun _ ↦ (y * I : ℂ)) (D.t 1) 0‖ = ‖1 + (h : ℂ) * (y * I)‖ := by
      have h5 := deltaExp_jump D hT0 (n := 0) (z := (y * I : ℂ)) (hs 0).2 (fun h ↦ by
        have := congrArg Complex.re h; simp at this)
      rw [zero_add, h0, TimeScale.deltaExp_self, mul_one, (hs 0).1] at h5
      rw [h5]
    have e2 : h * y ≤ ‖1 + (h : ℂ) * (y * I)‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      have : (1 + (h : ℂ) * (y * I)).im = h * y := by simp
      rw [this]; exact le_abs_self _
    have e3 : ‖oplusI (hN hh).T γ y (D.t 1)‖ ≤ y * Q := by
      rw [oplusI, hμ]
      calc ‖(γ : ℂ) + y * I + h * γ * (y * I)‖
          ≤ ‖(γ : ℂ)‖ + ‖(y * I : ℂ)‖ + ‖(h * γ * (y * I) : ℂ)‖ :=
            norm_add₃_le
        _ = γ + y + h * γ * y := by
            simp only [norm_mul, Complex.norm_I, Complex.norm_real, mul_one,
              Real.norm_of_nonneg hγ.le,
              Real.norm_of_nonneg hy.le, Real.norm_of_nonneg hh.le]
        _ ≤ y * Q := by simp only [Q]; nlinarith
    have e4 : 0 < ‖oplusI (hN hh).T γ y (D.t 1)‖ := norm_pos_iff.2 fun h ↦ by
      have h1 : (oplusI (hN hh).T γ y (D.t 1)).re = γ := by simp [oplusI]
      rw [h, Complex.zero_re] at h1
      exact hγ.ne h1
    have e5 : 1 / (y * Q) ^ 2 * (h * y) ≤ M / y ^ k := by
      refine le_trans ?_ h4
      rw [e1, norm_div, norm_one, norm_pow]
      gcongr
    have e6 : y ^ k = y ^ (k - 1) * y := by
      rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
    have e7 : 0 < y ^ (k - 1) := Real.rpow_pos_of_pos hy _
    rw [e6, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)] at e5
    rw [div_lt_iff₀ hh] at h1
    have e8 : 0 < y ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_left h1 e8]

/-! ### `P_{a,b}` -/

/-- **Theorem 5.2 for `P_{a,b}`**: absolute integrability of `F` on the curve is enough. -/
theorem theorem_5_2_pab {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c : ℝ} (hc : 0 ≤ c) {F : ℂ → ℂ}
    (hF : Admissible ![(a, true), (b, false)] (fun k ↦ ((![1, 1] : Fin 2 → ℕ) k : ℝ)) c F)
    (hFi : WeightedIntegrable ![(a, true), (b, false)]
      (fun k ↦ ((![1, 1] : Fin 2 → ℕ) k : ℝ)) c 0 F) :
    let f := bromwich (pab a b ha hb).T
      (contour ![(a, true), (b, false)] (fun k ↦ ((![1, 1] : Fin 2 → ℕ) k : ℝ)) c) F
    (∀ s ∈ convRegion (pab a b ha hb).T c, Inverts (pab a b ha hb).T f F s) ∧
      (pab a b ha hb).T.IsRdContinuous f ∧ ExpOrder (pab a b ha hb).T c f := by
  have hl : ∀ n, (pab a b ha hb).D.g n = (![(a, true), (b, false)] : Fin 2 → ℝ × Bool) (alt n) :=
    fun n ↦ by rw [GrainSeq.D_g]; by_cases h : n % 2 = 0 <;> simp [pab, alt, h]
  have hm : ∀ k, 0 < ((![(a, true), (b, false)] : Fin 2 → ℝ × Bool) k).1 := fun k ↦ by
    fin_cases k <;> simpa
  have hd : ∀ k, cnt alt 2 k = (![1, 1] : Fin 2 → ℕ) k := fun k ↦ by fin_cases k <;> rfl
  have hpos : ∀ k, 0 < (![1, 1] : Fin 2 → ℕ) k := fun k ↦ by fin_cases k <;> simp
  have hJ : ((Finset.range (2 - 1)).filter fun i ↦
      ((![(a, true), (b, false)] : Fin 2 → ℝ × Bool) (alt i)).2 = false).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simp [alt]
  have h := theorem_5_2_periodic (isT0_grainSeq _) (pab a b ha hb).D (grainSeq_zero _) hl hm two_pos
    alt_period hd hpos hc hF (by rw [hJ]; exact hFi)
  refine ⟨fun s hs ↦ h.1 s ?_, h.2⟩
  rwa [periodic_region (isT0_grainSeq _) (pab a b ha hb).D (grainSeq_zero _) hl hm two_pos
    alt_period
    hd hpos hc] at hs

end ErgodicLaplace
