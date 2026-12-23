/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.InversionTheorem
import ErgodicLaplace.Residues51

/-!
# Section 5: details of the proof of Theorem 5.2

`C_R` is the closed path in Figure 10. Its inner part `C₁` is the curve `Re_m(z) = c`, i.e. the
graphs of `±Y`, and its outer part is the boundary of a box (the paper takes a circle in the lower
pictures), run through *clockwise*; the curve is run through *counterclockwise* around its holes.

## Main statements

* `analyticAt_deltaExp`: `z ↦ e_z(t, 0)` is holomorphic at all points where no factor vanishes.
* `equation_5_2_closed`: the integral of `e_z(t, 0) F(z)` over the closed path `C_R` is `0`, so the
  second integral in (5.2) must be taken over `C₁` only.
* `figure_10_orientation`: with the directions above the integral of `F(z)/(s - z)` over `C_R` is
  `2πi F(s)`; with the reversed directions, as in the lower pictures, it is `-2πi F(s)`.
* `figure_10_winding`: the curve runs counterclockwise around each hole.
* `side_C3`, `side_C2`: the bounds on the other sides. The denominator on `C₂` and `C₄` is
  `y - |Im s|`; `side_C2_printed` shows that the printed one is not a lower bound.
* `curve_re_le_log`, `side_C2_quotient`: the quotient in the bound on `C₂` is bounded, because `|x|`
  grows at most like `log y` on the curve.
* `outer_circle`: the bound on the outer circle in Case 2.
-/

open Set Filter Topology MeasureTheory

open Complex (I)

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW
open BPCh3 (IsT0 HasLaplace laplaceKernel)

variable {T : TimeScale}

/-! ### The exponential function as a function of `z` -/

/-- At a jump the exponential function gets the factor `1 + s z`. Only this factor has to be
nonzero. -/
theorem deltaExp_jump (D : Decomposition T) (hT0 : (0 : ℝ) ∈ T) {n : ℕ} {z : ℂ}
    (hs : D.star n = false) (hz : 1 + (D.s n : ℂ) * z ≠ 0) :
    T.deltaExp (fun _ ↦ z) (D.t (n + 1)) 0 =
      (1 + (D.s n : ℂ) * z) * T.deltaExp (fun _ ↦ z) (D.t n) 0 := by
  have hcyl := T.isRdContinuous_cylinder (isRdContinuous_const T z)
  rw [← D.jump n hs]
  unfold TimeScale.deltaExp
  rw [← T.deltaIntegral_add_adjacent hcyl hT0 (D.mem n) (T.sigma_mem (D.mem n)), Complex.exp_add,
    T.deltaIntegral_sigma _ (D.mem n), mul_comm, D.mu_jump hs, Complex.real_smul,
    exp_mul_cylinder hz]

/-- **`z ↦ e_z(t, 0)` is holomorphic** at every `z` with `1 + s z ≠ 0` for the graininesses `s` of
the jumps. -/
theorem analyticAt_deltaExp (D : Decomposition T) (h0 : D.t 0 = 0) {z : ℂ}
    (hz : ∀ n, D.star n = false → 1 + (D.s n : ℂ) * z ≠ 0) {t : ℝ} (ht : t ∈ T) (ht0 : 0 ≤ t) :
    AnalyticAt ℂ (fun w ↦ T.deltaExp (fun _ ↦ w) t 0) z := by
  have hT0 : (0 : ℝ) ∈ T := h0 ▸ D.mem 0
  have key : ∀ n, AnalyticAt ℂ (fun w ↦ T.deltaExp (fun _ ↦ w) (D.t n) 0) z := fun n ↦ by
    induction n with
    | zero => simp only [h0, T.deltaExp_self]; exact analyticAt_const
    | succ n ih =>
      cases hs : D.star n
      · have h1 : AnalyticAt ℂ (fun w ↦ 1 + (D.s n : ℂ) * w) z := by fun_prop
        refine (h1.mul ih).congr ?_
        filter_upwards [h1.continuousAt.eventually_ne (hz n hs)] with w hw
        exact (deltaExp_jump D hT0 hs hw).symm
      · have h1 : AnalyticAt ℂ
            (fun w ↦ Complex.exp (((D.t (n + 1) - D.t n : ℝ) : ℂ) * w)) z := by fun_prop
        refine (h1.mul ih).congr (Eventually.of_forall fun w ↦ ?_)
        exact (deltaExp_dense D hT0 w hs (D.mem _) (D.lt_succ n).le le_rfl).symm
  obtain ⟨n, h1, h2⟩ := D.exists_block (h0.trans_le ht0)
  cases hs : D.star n
  · rw [D.eq_of_jump hs ht h1 h2]; exact key n
  · have h3 : AnalyticAt ℂ (fun w ↦ Complex.exp (((t - D.t n : ℝ) : ℂ) * w)) z := by fun_prop
    refine (h3.mul (key n)).congr (Eventually.of_forall fun w ↦ ?_)
    exact (deltaExp_dense D hT0 w hs ht h1 h2.le).symm

/-! ### The closed path -/

/-- The integral of `h dz` over the outer part of `C_R`, counterclockwise: the boundary of
`[a, b] × [-H, H]`, without the part of its left and right sides inside of the curve. If
`Y a = H`, the left side is missing, as in the "bending rectangle" of Case 1. -/
noncomputable def outerPart (Y : ℝ → ℝ) (h : ℂ → ℂ) (a b H : ℝ) : ℂ :=
  (∫ x in a..b, h (x + (-H : ℝ) * I)) - (∫ x in a..b, h (x + H * I)) +
    ((slab h Y (fun _ ↦ H) b + slab h (fun _ ↦ -H) (fun x ↦ -Y x) b) -
      (slab h Y (fun _ ↦ H) a + slab h (fun _ ↦ -H) (fun x ↦ -Y x) a))

/-- The integral of `h dz` over the closed path `C_R`: the curve counterclockwise around its holes,
the outer part clockwise. -/
noncomputable def closedPath (Y : ℝ → ℝ) (h : ℂ → ℂ) (a b H : ℝ) : ℂ :=
  (∫ x in a..b, curveFun Y h x) - outerPart Y h a b H

variable {Y : ℝ → ℝ} {F : ℂ → ℂ} {s : ℂ} {a b H : ℝ}

/-- **Cauchy's theorem for `C_R`.** -/
theorem closedPath_eq_zero {h : ℂ → ℂ} (hY : IsContour Y) (hab : a ≤ b)
    (hH : ∀ x ∈ Icc a b, Y x ≤ H) (hh : Outside Y h) : closedPath Y h a b H = 0 := by
  rw [closedPath, integral_outer hY hab hH fun x _ y hy ↦ hh x y hy, outerPart, sub_self]

/-- **Equation (5.2).** The integral of `e_z(t, 0) F(z)` over the closed path `C_R` is `0`, for
every size of `C_R`. So in (5.2) the limit over `C_R` is `0`, and the integral must be taken over
the part `C₁` of `C_R` on the curve. -/
theorem equation_5_2_closed {ι : Type*} [Fintype ι] {m : ι → ℝ × Bool} {l : ℕ → ι} {v : ι → ℝ}
    (D : Decomposition T) (h0 : D.t 0 = 0) (hl : ∀ n, D.g n = m (l n)) (hm : ∀ k, 0 < (m k).1)
    (hv : ∀ k, 0 < v k) [Nonempty (Scattered m)] {c : ℝ} (hc : 0 ≤ c) (hF : Admissible m v c F)
    {t : ℝ} (ht : t ∈ T) (ht0 : 0 ≤ t) (hab : a ≤ b) (hH : ∀ x ∈ Icc a b, contour m v c x ≤ H) :
    closedPath (contour m v c) (fun z ↦ T.deltaExp (fun _ ↦ z) t 0 * F z) a b H = 0 := by
  refine closedPath_eq_zero (isContour_contour hm hv hc) hab hH fun x y hxy ↦ ?_
  have h1 := growth_le_of_outside hm hv hxy
  refine (analyticAt_deltaExp D h0 (fun n hn h2 ↦ ?_) ht ht0).mul (hF.analytic _ h1)
  have h3 : (m (l n)).2 = false := by rw [← hl n]; exact hn
  have h4 : 1 + ((m (l n)).1 : ℂ) * (x + y * I) = 0 := by rw [← hl n]; exact h2
  rw [growth_of_zero h3 h4 (hv _).ne'] at h1
  exact absurd (log_growth (asympRegressive_ofReal hc hm) v).1 h1.not_gt

theorem outerPart_neg (h : ℂ → ℂ) : outerPart Y (fun z ↦ -h z) a b H = -outerPart Y h a b H := by
  simp only [outerPart, slab, intervalIntegral.integral_neg]; ring

/-- **Figure 10.** If the curve runs counterclockwise around its holes and the outer part
clockwise, the integral of `F(z)/(s - z)` over `C_R` is `2πi F(s)`. If both directions are
reversed, as in the lower pictures of Figure 10, it is `-2πi F(s)`. -/
theorem figure_10_orientation (hY : IsContour Y) (hF : Outside Y F) (hs : StrictlyOutside Y s)
    (ha : a < s.re) (hb : s.re < b) (hsH : |s.im| < H) (hH : ∀ x ∈ Icc a b, Y x ≤ H) :
    closedPath Y (fun z ↦ F z / (s - z)) a b H = 2 * Real.pi * I * F s ∧
      outerPart Y (fun z ↦ F z / (s - z)) a b H -
        ∫ x in a..b, curveFun Y (fun z ↦ F z / (s - z)) x = -(2 * Real.pi * I * F s) := by
  have h1 : outerPart Y (fun z ↦ F z / (s - z)) a b H = -remainder Y F s a b H := by
    have h2 : (fun z ↦ F z / (s - z)) = fun z ↦ -(F z / (z - s)) := by
      ext z; rw [← div_neg, neg_sub]
    rw [h2, outerPart_neg]; rfl
  have h2 := cauchy_truncated hY hF hs ha hb hsH hH
  rw [closedPath, h1, h2]
  constructor <;> ring

theorem analyticAt_inv_sub {p z : ℂ} (hz : z ≠ p) : AnalyticAt ℂ (fun z ↦ 1 / (z - p)) z :=
  analyticAt_kern hz

theorem winding_inside (hY : IsContour Y) (ha : Y a = 0) (hb : Y b = 0) {p : ℂ}
    (hap : a < p.re) (hpb : p.re < b) (hp : |p.im| < Y p.re) :
    ∫ x in a..b, curveFun Y (fun z ↦ 1 / (z - p)) x = 2 * Real.pi * I := by
  have hab : a ≤ b := (hap.trans hpb).le
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hY.continuous.continuousOn
  have hB' : ∀ x ∈ Icc a b, Y x ≤ B := fun x hx ↦ hB (mem_image_of_mem _ hx)
  rw [integral_outer hY hab hB' fun x _ y hy ↦ analyticAt_inv_sub fun h ↦ ?_]
  · have h1 : ∀ c : ℝ, Y c = 0 → c ≠ p.re → slab (fun z ↦ 1 / (z - p)) Y (fun _ ↦ B) c +
        slab (fun z ↦ 1 / (z - p)) (fun _ ↦ -B) (fun x ↦ -Y x) c =
          I * ∫ t in (-B)..B, (1 : ℂ) / ((c + t * I) - p) := fun c hc hcp ↦ by
      have hi : ∀ u v : ℝ, IntervalIntegrable
          (fun t : ℝ ↦ (1 : ℂ) / ((c + t * I) - p)) volume u v :=
        fun u v ↦ Continuous.intervalIntegrable (continuous_const.div (by fun_prop) fun t h ↦
          side_ne (s := p) hcp t (sub_eq_zero.1 h)) u v
      simp only [slab, hc, neg_zero]
      rw [← mul_add, add_comm, intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
    rw [h1 b hb hpb.ne', h1 a ha hap.ne, ← integral_rect_inv hap hpb
      (hp.trans_le (hB' _ ⟨hap.le, hpb.le⟩))]
    ring
  · rw [← h, re_add, im_add] at hp
    exact absurd hp hy.not_gt

theorem winding_outside (hY : IsContour Y) (ha : Y a = 0) (hb : Y b = 0) (hab : a ≤ b) {p : ℂ}
    (hp : Y p.re < |p.im|) : ∫ x in a..b, curveFun Y (fun z ↦ 1 / (z - p)) x = 0 := by
  rw [integral_inner hY hab fun x _ ↦ Or.inl fun y hy ↦ analyticAt_inv_sub fun h ↦ ?_]
  · simp [slab, ha, hb]
  · rw [← h, re_add, im_add] at hp
    exact absurd hp hy.not_gt

/-- The curve runs **counterclockwise around each hole**: if `Y` vanishes at `a` and `b`, the
winding number of the part between them is `1` around the points inside and `0` around the points
outside. -/
theorem figure_10_winding (hY : IsContour Y) (ha : Y a = 0) (hb : Y b = 0) {p : ℂ}
    (hap : a < p.re) (hpb : p.re < b) :
    (|p.im| < Y p.re → ∫ x in a..b, curveFun Y (fun z ↦ 1 / (z - p)) x = 2 * Real.pi * I) ∧
      (Y p.re < |p.im| → ∫ x in a..b, curveFun Y (fun z ↦ 1 / (z - p)) x = 0) :=
  ⟨winding_inside hY ha hb hap hpb, winding_outside hY ha hb (hap.trans hpb).le⟩

/-! ### The other sides -/

/-- **Theorem 5.2, Case 1, the side `C₃`.** -/
theorem side_C3 {y ε : ℝ} (hy : 0 ≤ y) (hys : y ≠ s.re)
    (hF : ∀ v ∈ Icc (-y) y, ‖F (y + v * I)‖ ≤ ε) :
    ‖∫ v in (-y)..y, F (y + v * I) / (s - (y + v * I))‖ ≤ ε * (2 * y / |y - s.re|) := by
  have hd : 0 < |y - s.re| := abs_pos.2 (sub_ne_zero.2 hys)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hF 0 ⟨by linarith, hy⟩)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -y) (b := y)
    (f := fun v : ℝ ↦ F (y + v * I) / (s - (y + v * I))) (C := ε / |y - s.re|) fun v hv ↦ by
      rw [uIoc_of_le (by linarith)] at hv
      rw [norm_div]
      refine div_le_div₀ hε (hF v ⟨hv.1.le, hv.2⟩) hd ?_
      have := Complex.abs_re_le_norm (s - (y + v * I))
      simpa [abs_sub_comm] using this
  refine h.trans_eq ?_
  rw [show y - -y = 2 * y by ring, abs_of_nonneg (show 0 ≤ 2 * y by linarith)]; ring

/-- **Theorem 5.2, Case 1, the side `C₂`**, with the lower bound `y - |Im s|` for `|s - z|`. The
side `C₄` is the mirror image: `σ = -1`. -/
theorem side_C2 {x y ε σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hxy : x ≤ y) (hys : |s.im| < y)
    (hF : ∀ u ∈ Icc x y, ‖F (u + (σ * y : ℝ) * I)‖ ≤ ε) :
    ‖∫ u in x..y, F (u + (σ * y : ℝ) * I) / (s - (u + (σ * y : ℝ) * I))‖ ≤
      ε * (|x - y| / (y - |s.im|)) := by
  have hd : 0 < y - |s.im| := by linarith
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hF x ⟨le_rfl, hxy⟩)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
    (f := fun u : ℝ ↦ F (u + (σ * y : ℝ) * I) / (s - (u + (σ * y : ℝ) * I)))
    (C := ε / (y - |s.im|)) fun u hu ↦ by
      rw [uIoc_of_le hxy] at hu
      rw [norm_div]
      refine div_le_div₀ hε (hF u ⟨hu.1.le, hu.2⟩) hd ?_
      have h1 := Complex.abs_im_le_norm (s - (u + (σ * y : ℝ) * I))
      refine le_trans ?_ h1
      have h2 : (s - (u + (σ * y : ℝ) * I)).im = s.im - σ * y := by simp
      rw [h2]
      have h3 := neg_abs_le s.im
      have h4 := le_abs_self s.im
      rcases hσ with rfl | rfl
      · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (le_abs_self _)
  refine h.trans_eq ?_
  rw [abs_sub_comm]; ring

/-- The printed denominator on `C₂` is not a lower bound for `|s - z|`: take `s = 1`, `x = -10`,
`y = 10` and `z = 1 + 10i`. -/
theorem side_C2_printed : ∃ (s : ℂ) (x y u : ℝ), 0 < s.re ∧ u ∈ Icc x y ∧
    ‖s - (u + y * I)‖ < |(|x - y| - s.re)| := by
  refine ⟨1, -10, 10, 1, by simp, by norm_num, ?_⟩
  have h1 : (1 : ℂ) - ((1 : ℝ) + (10 : ℝ) * I) = -(10 * I) := by push_cast; ring
  rw [h1, norm_neg, norm_mul, Complex.norm_I]
  norm_num [abs_of_neg, abs_of_pos]

/-- **On the curve `|x|` grows at most like `log |y|`.** -/
theorem curve_re_le_log {ι : Type*} [Fintype ι] {m : ι → ℝ × Bool} {v : ι → ℝ}
    (hm : ∀ k, 0 < (m k).1) (hv : ∀ k, 0 < v k) [Nonempty (Scattered m)] {c : ℝ} (hc : 0 ≤ c) :
    ∃ C, 0 ≤ C ∧ ∀ x y : ℝ, growth m v (x + y * I) = growth m v c →
      |x| ≤ C * (1 + Real.log (1 + |y|)) := by
  classical
  have hlog : ∀ y : ℝ, 0 ≤ Real.log (1 + |y|) := fun y ↦
    Real.log_nonneg (by linarith [abs_nonneg y])
  by_cases hdisc : ∀ k, (m k).2 = false
  · have : Nonempty ι := ⟨(Classical.arbitrary (Scattered m)).1⟩
    obtain ⟨M, hM⟩ := exists_curve_bound hdisc hm hv hc
    refine ⟨|M|, abs_nonneg _, fun x y h ↦ ?_⟩
    have h1 := (Complex.abs_re_le_norm _).trans (hM _ h)
    rw [re_add] at h1
    nlinarith [hlog y, abs_nonneg M, le_abs_self M]
  push Not at hdisc
  obtain ⟨k₀, hk₀⟩ := hdisc
  replace hk₀ : (m k₀).2 = true := by simpa using hk₀
  set S := ∑ k, (m k).1
  set V := ∑ k, v k
  set A := v k₀ * (m k₀).1
  have hS : ∀ k, (m k).1 ≤ S := fun k ↦
    Finset.single_le_sum (f := fun k ↦ (m k).1) (fun k _ ↦ (hm k).le) (Finset.mem_univ k)
  have hS0 : 0 < S := (hm k₀).trans_le (hS _)
  have hA : 0 < A := mul_pos (hv _) (hm _)
  have hV : 0 < V := Finset.sum_pos (fun k _ ↦ hv k) ⟨k₀, Finset.mem_univ _⟩
  obtain ⟨g1, g2⟩ := log_growth (asympRegressive_ofReal hc hm) v
  set L := Real.log (growth m v c)
  set N := 2 * V * S / A + 1
  have hN : 1 ≤ N := by have : 0 ≤ 2 * V * S / A := by positivity
                        linarith
  have hlN := Real.log_nonneg hN
  have hlS : 0 ≤ Real.log (1 + S) := Real.log_nonneg (by linarith)
  refine ⟨c + 2 / A * (V * (1 + Real.log N + Real.log (1 + S)) + |L| + V), by positivity,
    fun x y h ↦ ?_⟩
  have hy := abs_nonneg y
  have hly := hlog y
  rcases le_or_gt 0 x with hx | hx
  · have h1 := re_le_of_growth_le hm hv hc h.le
    rw [re_add] at h1
    rw [abs_of_nonneg hx]
    have h2 : 0 ≤ 2 / A * (V * (1 + Real.log N + Real.log (1 + S)) + |L| + V) := by positivity
    nlinarith
  · -- all terms are bounded by the logarithm
    have hreg := asympRegressive_of_growth_eq hm hv hc h
    obtain ⟨-, g3⟩ := log_growth hreg v
    rw [h] at g3
    set W := Real.log (1 + S * |x|) + (Real.log (1 + S) + Real.log (1 + |y|))
    have hSx : 0 < 1 + S * |x| := by positivity
    have hW : 0 ≤ W := by
      have := Real.log_nonneg (show 1 ≤ 1 + S * |x| by nlinarith [abs_nonneg x])
      positivity
    have hterm : ∀ k, v k * weight (x + y * I) (m k) ≤
        v k * W - if k = k₀ then A * |x| else 0 := fun k ↦ by
      have hvk := hv k
      have hmk := hm k
      rcases hb : m k with ⟨a, b⟩
      have ha : 0 < a := by rw [hb] at hmk; exact hmk
      have haS : a ≤ S := by have := hS k; rw [hb] at this; exact this
      cases b
      · rw [ite_eq_right (by rintro rfl; rw [hb] at hk₀; exact absurd hk₀ (by simp)), sub_zero]
        refine mul_le_mul_of_nonneg_left ?_ hvk.le
        rw [weight_false]
        have h5 : 0 < ‖1 + (a : ℂ) * (x + y * I)‖ := by
          have h6 := hreg k (by rw [hb])
          rw [hb] at h6; exact norm_pos_iff.2 h6
        have h6 : ‖1 + (a : ℂ) * (x + y * I)‖ ≤ (1 + S * |x|) * ((1 + S) * (1 + |y|)) := by
          calc ‖1 + (a : ℂ) * (x + y * I)‖ ≤ 1 + a * (|x| + |y|) := by
                refine (norm_add_le _ _).trans ?_
                rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
                gcongr
                refine (norm_add_le _ _).trans ?_
                simp
            _ ≤ 1 + S * (|x| + |y|) := by gcongr
            _ ≤ (1 + S * |x|) * ((1 + S) * (1 + |y|)) := by
                have e1 : 0 ≤ S * |x| := by positivity
                have e2 : 0 ≤ S * |y| := by positivity
                have e3 : 0 ≤ S + |y| := by positivity
                nlinarith [mul_nonneg e1 e2, mul_nonneg e1 e3]
        refine (Real.log_le_log h5 h6).trans_eq ?_
        rw [Real.log_mul hSx.ne' (by positivity), Real.log_mul (by positivity) (by positivity)]
      · rw [weight_true, re_add]
        by_cases hk : k = k₀
        · subst hk
          have : A = v k * a := by simp only [A, hb]
          rw [ite_eq_left rfl, this, abs_of_neg hx]
          nlinarith [mul_nonneg hvk.le hW]
        · rw [ite_eq_right hk, sub_zero]
          exact mul_le_mul_of_nonneg_left ((mul_neg_of_pos_of_neg ha hx).le.trans hW) hvk.le
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _)]
      at hsum
    have h7 : L ≤ V * W - A * |x| := g3.trans_le hsum
    have h8 : Real.log (1 + S * |x|) ≤ (1 + S * |x|) / N - 1 + Real.log N := by
      have := Real.log_le_sub_one_of_pos (show 0 < (1 + S * |x|) / N by positivity)
      rw [Real.log_div hSx.ne' (by positivity)] at this
      linarith
    have h9 : V * ((1 + S * |x|) / N - 1) ≤ A * |x| / 2 := by
      have hNpos : 0 < N := by linarith
      have e1 : 1 / N ≤ 1 := by rw [div_le_one hNpos]; exact hN
      have e2 : V * S / N ≤ A / 2 := by
        rw [div_le_iff₀ hNpos]
        have : A * (2 * V * S / A) = 2 * V * S := by field_simp
        simp only [N]; nlinarith
      have e3 : V * ((1 + S * |x|) / N - 1) = V * (1 / N - 1) + V * S / N * |x| := by ring
      rw [e3]
      nlinarith [mul_le_mul_of_nonneg_right e2 (abs_nonneg x)]
    have h10 : A * |x| / 2 ≤ V * (Real.log N + Real.log (1 + S)) + V * Real.log (1 + |y|) + |L| :=
      by
      have := neg_abs_le L
      have h11 := mul_le_mul_of_nonneg_left h8 hV.le
      simp only [W] at h7
      nlinarith
    have h12 : |x| ≤
        2 / A * (V * (Real.log N + Real.log (1 + S)) + V * Real.log (1 + |y|) + |L|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hA]; linarith
    refine h12.trans ?_
    have e4 : 0 ≤ V * (1 + Real.log N + Real.log (1 + S)) + |L| := by positivity
    have e5 := mul_nonneg e4 hly
    calc 2 / A * (V * (Real.log N + Real.log (1 + S)) + V * Real.log (1 + |y|) + |L|)
        ≤ 2 / A * ((V * (1 + Real.log N + Real.log (1 + S)) + |L| + V) *
          (1 + Real.log (1 + |y|))) := by
          gcongr; nlinarith
      _ ≤ _ := by
          have : 0 ≤ c * (1 + Real.log (1 + |y|)) := by positivity
          linarith

/-- **The quotient in the bound on `C₂` is bounded**: on the curve it is at most `4` for large
`y`. -/
theorem side_C2_quotient {ι : Type*} [Fintype ι] {m : ι → ℝ × Bool} {v : ι → ℝ}
    (hm : ∀ k, 0 < (m k).1) (hv : ∀ k, 0 < v k) [Nonempty (Scattered m)] {c : ℝ} (hc : 0 ≤ c)
    (s : ℂ) : ∃ R, ∀ x y : ℝ, growth m v (x + y * I) = growth m v c → R ≤ y →
      |x - y| / (y - |s.im|) ≤ 4 := by
  obtain ⟨C, hC, h⟩ := curve_re_le_log hm hv hc
  have h1 : ∀ᶠ y : ℝ in atTop, C * (1 + Real.log (1 + |y|)) ≤ y := by
    have h2 : Tendsto (fun y : ℝ ↦ Real.log (1 + y) / (1 + y)) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_atTop_add_const_left _ 1 tendsto_id) |>.congr fun y ↦ by simp
    have h3 : ∀ᶠ y : ℝ in atTop, Real.log (1 + y) / (1 + y) < 1 / (4 * (C + 1)) :=
      h2.eventually_lt_const (by positivity)
    filter_upwards [h3, eventually_ge_atTop (2 * C + 1)] with y hy hy1
    have hy0 : 0 ≤ y := by linarith
    rw [abs_of_nonneg hy0]
    rw [div_lt_div_iff₀ (by linarith) (by positivity)] at hy
    have h4 : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith)
    nlinarith
  obtain ⟨R, hR⟩ := eventually_atTop.1 h1
  refine ⟨max R (2 * |s.im| + 1), fun x y hxy hy ↦ ?_⟩
  have h2 := (h x y hxy).trans (hR y ((le_max_left _ _).trans hy))
  have h3 : 2 * |s.im| + 1 ≤ y := (le_max_right _ _).trans hy
  have h4 := abs_nonneg s.im
  rw [div_le_iff₀ (by linarith)]
  have h5 : |x - y| ≤ |x| + |y| := abs_sub _ _
  rw [abs_of_nonneg (show 0 ≤ y by linarith)] at h5
  linarith

/-- **Theorem 5.2, Case 2, the outer circle.** If `|F| ≤ ε` on the circle of radius `R > |s|`, the
integral over it is at most `ε · 2πR/(R - |s|)`. -/
theorem outer_circle {R ε : ℝ} (hR : ‖s‖ < R) (hF : ∀ z, ‖z‖ = R → ‖F z‖ ≤ ε) :
    ‖∮ z in C(0, R), F z / (s - z)‖ ≤ ε * (2 * Real.pi * R / (R - ‖s‖)) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR.le
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hF R (by simp [abs_of_nonneg hR0]))
  refine (circleIntegral.norm_integral_le_of_norm_le_const hR0 (C := ε / (R - ‖s‖))
    fun z hz ↦ ?_).trans_eq (by ring)
  have hz' : ‖z‖ = R := by simpa using hz
  rw [norm_div]
  refine div_le_div₀ hε (hF z hz') (by linarith) ?_
  rw [norm_sub_rev, ← hz']; exact norm_sub_norm_le _ _

end ErgodicLaplace
