/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Cauchy

/-!
# Cauchy's integral formula for the contour of Section 5

## Main statements

* `cauchy_truncated`: Cauchy's formula for a point outside, with explicit remainder.
* `cauchy_curve`: Cauchy's formula for functions that are holomorphic outside of the contour and
  tend to `0` at infinity.
-/

open Set Filter Topology MeasureTheory Metric

open Complex (I)

namespace ErgodicLaplace

variable {Y : ℝ → ℝ} {F : ℂ → ℂ} {s : ℂ} {a b c H K : ℝ}

/-- `F` is holomorphic outside of the contour and on it. -/
def Outside (Y : ℝ → ℝ) (F : ℂ → ℂ) : Prop := ∀ x y : ℝ, Y x ≤ |y| → AnalyticAt ℂ F (x + y * I)

/-- `s` lies outside of the contour, not on it. -/
def StrictlyOutside (Y : ℝ → ℝ) (s : ℂ) : Prop :=
  Y s.re < |s.im| ∨ Y =ᶠ[𝓝 s.re] fun _ ↦ 0

/-- The remainder in Cauchy's formula: the integral of `F(z)/(z - s)` over the box
`[a, b] × [-H, H]`, without the part of its left and right sides inside of the contour. -/
noncomputable def remainder (Y : ℝ → ℝ) (F : ℂ → ℂ) (s : ℂ) (a b H : ℝ) : ℂ :=
  (∫ x in a..b, F (x + (-H : ℝ) * I) / ((x + (-H : ℝ) * I) - s)) -
      (∫ x in a..b, F (x + H * I) / ((x + H * I) - s)) +
    ((slab (fun z ↦ F z / (z - s)) Y (fun _ ↦ H) b +
        slab (fun z ↦ F z / (z - s)) (fun _ ↦ -H) (fun x ↦ -Y x) b) -
      (slab (fun z ↦ F z / (z - s)) Y (fun _ ↦ H) a +
        slab (fun z ↦ F z / (z - s)) (fun _ ↦ -H) (fun x ↦ -Y x) a))

/-- `1/(z - s)`. -/
noncomputable def kern (s z : ℂ) : ℂ := 1 / (z - s)

theorem analyticAt_kern {z : ℂ} (hz : z ≠ s) : AnalyticAt ℂ (kern s) z := by
  have h : z - s ≠ 0 := sub_ne_zero.2 hz
  have h1 : AnalyticAt ℂ (fun w ↦ 1 / (w - s)) z := by fun_prop (disch := assumption)
  exact h1

theorem analyticAt_dslope {z : ℂ} (hs : AnalyticAt ℂ F s) (hz : AnalyticAt ℂ F z) :
    AnalyticAt ℂ (dslope F s) z := by
  have hO : IsOpen {z : ℂ | AnalyticAt ℂ F z} := isOpen_analyticAt ℂ F
  have hd : DifferentiableOn ℂ F {z : ℂ | AnalyticAt ℂ F z} := fun w hw ↦
    hw.differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope (hO.mem_nhds hs)).2 hd).analyticAt (hO.mem_nhds hz)

theorem dslope_split {z : ℂ} (hz : z ≠ s) :
    dslope F s z = F z / (z - s) - F s * kern s z := by
  rw [dslope_of_ne _ hz, slope_def_field, kern]; ring

/-- A point on the contour is not strictly outside. -/
theorem ne_of_strictlyOutside (hs : StrictlyOutside Y s) {x y : ℝ}
    (hx : ¬Y =ᶠ[𝓝 x] fun _ ↦ 0) (hy : |y| ≤ Y x) : (x + y * I : ℂ) ≠ s := fun h ↦ by
  have h1 : s.re = x := by rw [← h]; simp
  have h2 : s.im = y := by rw [← h]; simp
  rcases hs with hs | hs
  · rw [h1, h2] at hs; exact absurd hs (not_lt.2 hy)
  · rw [h1] at hs; exact hx hs

theorem curveFun_split (hY : IsContour Y) (hs : StrictlyOutside Y s) (x : ℝ) :
    curveFun Y (fun z ↦ F z / (s - z)) x =
      -(curveFun Y (dslope F s) x + F s * curveFun Y (kern s) x) := by
  by_cases hx : Y =ᶠ[𝓝 x] fun _ ↦ 0
  · simp [curveFun_eq_zero hx]
  · have n1 := ne_of_strictlyOutside hs hx (y := -Y x)
      (by rw [abs_neg, abs_of_nonneg (hY.nonneg x)])
    have n2 := ne_of_strictlyOutside hs hx (y := Y x) (abs_of_nonneg (hY.nonneg x)).le
    have e : ∀ z, F z / (s - z) = -(F z / (z - s)) := fun z ↦ by rw [← neg_sub z s, div_neg]
    simp only [curveFun, dslope_split n1, dslope_split n2, e]
    ring

theorem side_ne (hc : c ≠ s.re) (t : ℝ) : (c + t * I : ℂ) ≠ s := fun h ↦ hc (by rw [← h]; simp)

theorem end_ne (hK : K ≠ s.im) (t : ℝ) : (t + K * I : ℂ) ≠ s := fun h ↦ hK (by rw [← h]; simp)

/-- The part of a horizontal side. -/
theorem horizontal_split (hab : a ≤ b) (hF : Outside Y F) (hK : K ≠ s.im)
    (hH : ∀ x ∈ Icc a b, Y x ≤ |K|) : ∫ x in a..b, dslope F s (x + K * I) =
      (∫ x in a..b, F (x + K * I) / ((x + K * I) - s)) - F s * ∫ x in a..b, kern s (x + K * I) := by
  have i1 : IntervalIntegrable (fun t : ℝ ↦ F (t + K * I) / ((t + K * I) - s)) volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun t : ℝ ↦ F (t + K * I)) t :=
      ContinuousAt.comp_of_eq (hF t K (hH t (by rwa [uIcc_of_le hab] at ht))).continuousAt
        (by fun_prop : ContinuousAt (fun t : ℝ ↦ (t + K * I : ℂ)) t) rfl
    exact h1.div (by fun_prop) (sub_ne_zero.2 (end_ne hK t))
  have i2 : IntervalIntegrable (fun t : ℝ ↦ kern s (t + K * I)) volume a b := by
    refine ContinuousOn.intervalIntegrable fun t _ ↦ ContinuousAt.continuousWithinAt ?_
    exact ContinuousAt.comp_of_eq (g := kern s) (analyticAt_kern (end_ne hK t)).continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ (t + K * I : ℂ)) t) rfl
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 (i2.const_mul _)]
  exact intervalIntegral.integral_congr fun t _ ↦ dslope_split (end_ne hK t)

theorem intervalIntegrable_kern (hc : c ≠ s.re) (u v : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ kern s (c + t * I)) volume u v := by
  refine ContinuousOn.intervalIntegrable fun t _ ↦ ContinuousAt.continuousWithinAt ?_
  exact ContinuousAt.comp_of_eq (g := kern s) (analyticAt_kern (side_ne hc t)).continuousAt
    (by fun_prop : ContinuousAt (fun t : ℝ ↦ (c + t * I : ℂ)) t) rfl

/-- The part of a vertical side. -/
theorem slab_split (hF : Outside Y F) (hc : c ≠ s.re) (W₁ W₂ : ℝ → ℝ)
    (hW : ∀ t ∈ uIcc (W₁ c) (W₂ c), Y c ≤ |t|) : slab (dslope F s) W₁ W₂ c =
      slab (fun z ↦ F z / (z - s)) W₁ W₂ c - F s * slab (kern s) W₁ W₂ c := by
  have i1 : IntervalIntegrable (fun t : ℝ ↦ F (c + t * I) / ((c + t * I) - s)) volume
      (W₁ c) (W₂ c) := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun t : ℝ ↦ F (c + t * I)) t :=
      ContinuousAt.comp_of_eq (hF c t (hW t ht)).continuousAt
        (by fun_prop : ContinuousAt (fun t : ℝ ↦ (c + t * I : ℂ)) t) rfl
    exact h1.div (by fun_prop) (sub_ne_zero.2 (side_ne hc t))
  have e : ∫ t in W₁ c..W₂ c, dslope F s (c + t * I) =
      ∫ t in W₁ c..W₂ c, (F (c + t * I) / ((c + t * I) - s) - F s * kern s (c + t * I)) :=
    intervalIntegral.integral_congr fun t _ ↦ dslope_split (side_ne hc t)
  simp only [slab]
  rw [e, intervalIntegral.integral_sub i1 ((intervalIntegrable_kern hc _ _).const_mul _),
    intervalIntegral.integral_const_mul]
  ring

theorem slab_kern (hc : c ≠ s.re) : slab (kern s) Y (fun _ ↦ H) c +
    slab (kern s) (fun _ ↦ -H) (fun x ↦ -Y x) c + slab (kern s) (fun x ↦ -Y x) Y c =
      I * ∫ t in (-H)..H, kern s (c + t * I) := by
  have i := intervalIntegrable_kern hc
  rw [← intervalIntegral.integral_add_adjacent_intervals (i (-H) (-Y c)) (i _ H),
    ← intervalIntegral.integral_add_adjacent_intervals (i (-Y c) (Y c)) (i _ H)]
  simp only [slab]; ring

/-- **Cauchy's formula** for a point outside of the contour, with explicit remainder. -/
theorem cauchy_truncated (hY : IsContour Y) (hF : Outside Y F) (hs : StrictlyOutside Y s)
    (ha : a < s.re) (hb : s.re < b) (hsH : |s.im| < H) (hH : ∀ x ∈ Icc a b, Y x ≤ H) :
    ∫ x in a..b, curveFun Y (fun z ↦ F z / (s - z)) x =
      2 * Real.pi * I * F s - remainder Y F s a b H := by
  have hab : a ≤ b := (ha.trans hb).le
  have hH0 : 0 ≤ H := (abs_nonneg _).trans hsH.le
  have hYs : Y s.re ≤ |s.im| := by
    rcases hs with h | h
    · exact h.le
    · rw [h.eq_of_nhds]; exact abs_nonneg _
  have hFs : AnalyticAt ℂ F s := by have := hF s.re s.im hYs; rwa [Complex.re_add_im] at this
  have hpos : ∀ x, |Y x| = Y x := fun x ↦ abs_of_nonneg (hY.nonneg x)
  have o1 := integral_outer (h := dslope F s) hY hab hH fun x _ y hy ↦
    analyticAt_dslope hFs (hF x y hy)
  have o2 := integral_inner (h := kern s) hY hab fun x _ ↦ by
    by_cases hx : Y =ᶠ[𝓝 x] fun _ ↦ 0
    · exact Or.inr hx
    · exact Or.inl fun y hy ↦ analyticAt_kern (ne_of_strictlyOutside hs hx hy)
  have o3 : (∫ x in a..b, kern s (x + (-H : ℝ) * I)) - (∫ x in a..b, kern s (x + H * I)) +
      (I * ∫ t in (-H)..H, kern s (b + t * I)) - (I * ∫ t in (-H)..H, kern s (a + t * I)) =
        2 * Real.pi * I := integral_rect_inv ha hb hsH
  have hup : ∀ c ∈ Icc a b, ∀ t ∈ uIcc (Y c) H, Y c ≤ |t| := fun c hc t ht ↦ by
    rw [uIcc_of_le (hH c hc)] at ht; exact ht.1.trans (le_abs_self t)
  have hdn : ∀ c ∈ Icc a b, ∀ t ∈ uIcc (-H) (-Y c), Y c ≤ |t| := fun c hc t ht ↦ by
    rw [uIcc_of_le (neg_le_neg (hH c hc))] at ht; exact (le_neg.1 ht.2).trans (neg_le_abs t)
  have ma : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have mb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 hsH
  rw [horizontal_split hab hF h2.ne' (by rwa [abs_of_nonneg hH0]),
    horizontal_split hab hF h1.ne (by rwa [abs_neg, abs_of_nonneg hH0]),
    slab_split hF ha.ne Y (fun _ ↦ H) (hup a ma),
    slab_split hF hb.ne' Y (fun _ ↦ H) (hup b mb),
    slab_split hF ha.ne (fun _ ↦ -H) (fun x ↦ -Y x) (hdn a ma),
    slab_split hF hb.ne' (fun _ ↦ -H) (fun x ↦ -Y x) (hdn b mb)] at o1
  have qa := slab_kern (s := s) (Y := Y) (H := H) ha.ne
  have qb := slab_kern (s := s) (Y := Y) (H := H) hb.ne'
  have c1 : IntervalIntegrable (curveFun Y (dslope F s)) volume a b :=
    intervalIntegrable_curveFun hY hab fun x _ ↦ Or.inl
      ⟨analyticAt_dslope hFs (hF x _ (by rw [abs_neg, hpos])),
        analyticAt_dslope hFs (hF x _ (by rw [hpos]))⟩
  have c2 : IntervalIntegrable (curveFun Y (kern s)) volume a b := by
    refine intervalIntegrable_curveFun hY hab fun x _ ↦ ?_
    by_cases hx : Y =ᶠ[𝓝 x] fun _ ↦ 0
    · exact Or.inr hx
    · exact Or.inl ⟨analyticAt_kern (ne_of_strictlyOutside hs hx (by rw [abs_neg, hpos])),
        analyticAt_kern (ne_of_strictlyOutside hs hx (hpos x).le)⟩
  have e : ∫ x in a..b, curveFun Y (fun z ↦ F z / (s - z)) x =
      ∫ x in a..b, -(curveFun Y (dslope F s) x + F s * curveFun Y (kern s) x) :=
    intervalIntegral.integral_congr fun x _ ↦ curveFun_split hY hs x
  rw [e, intervalIntegral.integral_neg, intervalIntegral.integral_add c1 (c2.const_mul _),
    intervalIntegral.integral_const_mul, o1, o2, remainder]
  linear_combination F s * o3 + F s * qb - F s * qa

/-! ### Large boxes -/

/-- `F(z) → 0` as `|z| → ∞` outside of the contour. -/
def VanishesOutside (Y : ℝ → ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∃ R, ∀ x y : ℝ, Y x ≤ |y| → R ≤ ‖(x + y * I : ℂ)‖ → ‖F (x + y * I)‖ ≤ ε

theorem norm_slab_le {h : ℂ → ℂ} {W₁ W₂ : ℝ → ℝ} {x C : ℝ} (hle : W₁ x ≤ W₂ x)
    (hC : ∀ t ∈ Icc (W₁ x) (W₂ x), ‖h (x + t * I)‖ ≤ C) :
    ‖slab h W₁ W₂ x‖ ≤ C * (W₂ x - W₁ x) := by
  rw [slab, norm_mul, Complex.norm_I, one_mul, ← abs_of_nonneg (sub_nonneg.2 hle)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ hC t ?_
  rw [uIoc_of_le hle] at ht
  exact ⟨ht.1.le, ht.2⟩

/-- The remainder is small for the box `[a, 2M] × [-2M, 2M]`, if `max (-a) (Y a) = M`. -/
theorem norm_remainder_le (hY : IsContour Y) {M ε : ℝ} (hM : 0 < M) (hs : ‖s‖ ≤ M / 2)
    (haM : -M ≤ a) (ha0 : a ≤ 0) (ha : M ≤ -a ∨ M ≤ Y a) (hH : ∀ x ∈ Icc a (2 * M), Y x ≤ 2 * M)
    (hF : ∀ x y : ℝ, Y x ≤ |y| → M ≤ ‖(x + y * I : ℂ)‖ → ‖F (x + y * I)‖ ≤ ε) :
    ‖remainder Y F s a (2 * M) (2 * M)‖ ≤ 28 * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hF 0 (max (Y 0) M)
    ((le_max_left _ _).trans (le_abs_self _)) (by
      have : ‖(((0 : ℝ) : ℂ) + (max (Y 0) M : ℝ) * I)‖ = |max (Y 0) M| := by simp
      rw [this]; exact (le_max_right _ _).trans (le_abs_self _)))
  have key : ∀ x y : ℝ, Y x ≤ |y| → M ≤ ‖(x + y * I : ℂ)‖ →
      ‖F (x + y * I) / ((x + y * I) - s)‖ ≤ 2 * ε / M := fun x y h1 h2 ↦ by
    have h3 : M / 2 ≤ ‖(x + y * I : ℂ) - s‖ := by
      have := norm_sub_norm_le (x + y * I : ℂ) s; linarith
    rw [norm_div, div_le_div_iff₀ (by linarith) hM]
    have := hF x y h1 h2
    nlinarith [norm_nonneg (F (x + y * I))]
  have hre : ∀ x y : ℝ, |x| ≤ ‖(x + y * I : ℂ)‖ := fun x y ↦ by
    simpa using Complex.abs_re_le_norm (x + y * I : ℂ)
  have him : ∀ x y : ℝ, |y| ≤ ‖(x + y * I : ℂ)‖ := fun x y ↦ by
    simpa using Complex.abs_im_le_norm (x + y * I : ℂ)
  have hab : a ≤ 2 * M := by linarith
  have h2M : |2 * M| = 2 * M := abs_of_nonneg (by linarith)
  have hend : ∀ K : ℝ, |K| = 2 * M →
      ‖∫ x in a..2 * M, F (x + K * I) / ((x + K * I) - s)‖ ≤ 6 * ε := fun K hK ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ε / M) fun x hx ↦ ?_).trans
      ?_
    · rw [uIoc_of_le hab] at hx
      exact key x K (by rw [hK]; exact hH x ⟨hx.1.le, hx.2⟩) (by have := him x K; linarith)
    · rw [abs_of_nonneg (by linarith), div_mul_eq_mul_div, div_le_iff₀ hM]
      nlinarith
  have hside : ∀ c ∈ Icc a (2 * M), (∀ y : ℝ, Y c ≤ |y| → M ≤ ‖(c + y * I : ℂ)‖) →
      ‖slab (fun z ↦ F z / (z - s)) Y (fun _ ↦ 2 * M) c‖ ≤ 4 * ε ∧
      ‖slab (fun z ↦ F z / (z - s)) (fun _ ↦ -(2 * M)) (fun x ↦ -Y x) c‖ ≤ 4 * ε :=
    fun c hc hcM ↦ by
      have h0 := hY.nonneg c
      have h1 := hH c hc
      constructor
      · refine (norm_slab_le (C := 2 * ε / M) (W₁ := Y) (W₂ := fun _ ↦ 2 * M) h1
          fun t ht ↦ ?_).trans ?_
        · have := ht.1.trans (le_abs_self t)
          exact key c t this (hcM t this)
        · rw [div_mul_eq_mul_div, div_le_iff₀ hM]; nlinarith
      · refine (norm_slab_le (C := 2 * ε / M) (W₁ := fun _ ↦ -(2 * M))
          (W₂ := fun x ↦ -Y x) (neg_le_neg h1) fun t ht ↦ ?_).trans ?_
        · have h2 : t ≤ -Y c := ht.2
          have : Y c ≤ |t| := by linarith [neg_le_abs t]
          exact key c t this (hcM t this)
        · rw [div_mul_eq_mul_div, div_le_iff₀ hM]; nlinarith
  obtain ⟨a1, a2⟩ := hside a ⟨le_rfl, hab⟩ fun y hy ↦ by
    rcases ha with h | h
    · exact h.trans ((neg_le_abs a).trans (hre a y))
    · exact h.trans (hy.trans (him a y))
  obtain ⟨b1, b2⟩ := hside (2 * M) ⟨hab, le_rfl⟩ fun y _ ↦ by have := hre (2 * M) y; linarith
  have e1 := hend (2 * M) h2M
  have e2 := hend (-(2 * M)) (by rw [abs_neg, h2M])
  rw [remainder]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
  have t1 := norm_add_le (slab (fun z ↦ F z / (z - s)) Y (fun _ ↦ 2 * M) a)
    (slab (fun z ↦ F z / (z - s)) (fun _ ↦ -(2 * M)) (fun x ↦ -Y x) a)
  have t2 := norm_add_le (slab (fun z ↦ F z / (z - s)) Y (fun _ ↦ 2 * M) (2 * M))
    (slab (fun z ↦ F z / (z - s)) (fun _ ↦ -(2 * M)) (fun x ↦ -Y x) (2 * M))
  linarith

/-- Boxes whose left side is far away: `-M ≤ a ≤ 0` with `max (-a) (Y a) = M`. -/
theorem exists_left (hY : IsContour Y) {M : ℝ} (hM : 0 < M) (h0 : Y 0 < M) :
    ∃ a, -M ≤ a ∧ a ≤ 0 ∧ (M ≤ -a ∨ M ≤ Y a) ∧ ∀ x ∈ Icc a 0, Y x ≤ M := by
  have hYc := hY.continuous
  set S := {x | x ∈ Icc (-M) 0 ∧ M ≤ max (-x) (Y x)}
  have hS : IsCompact S := isCompact_Icc.inter_right 
    (isClosed_le continuous_const (continuous_neg.max hYc))
  have hne : S.Nonempty := ⟨-M, ⟨le_rfl, by linarith⟩, by simp⟩
  have hmem : sSup S ∈ S := hS.sSup_mem hne
  set a := sSup S
  have hlt : ∀ x, a < x → x ≤ 0 → Y x < M := fun x hx hx0 ↦ by
    by_contra h
    have : x ∈ S := ⟨⟨hmem.1.1.trans hx.le, hx0⟩, (not_lt.1 h).trans (le_max_right _ _)⟩
    exact absurd (le_csSup hS.bddAbove this) (not_le.2 hx)
  have ha0 : a ≠ 0 := fun h ↦ by
    have := hmem.2
    rw [h, neg_zero] at this
    exact absurd this (not_le.2 (max_lt hM h0))
  have ha0' : a < 0 := lt_of_le_of_ne hmem.1.2 ha0
  refine ⟨a, hmem.1.1, hmem.1.2, le_max_iff.1 hmem.2, fun x hx ↦ ?_⟩
  rcases hx.1.eq_or_lt with h | h
  · subst h
    refine le_of_tendsto (hYc.continuousAt.mono_left nhdsWithin_le_nhds :
      Tendsto Y (𝓝[>] a) (𝓝 (Y a))) ?_
    filter_upwards [Ioo_mem_nhdsGT ha0'] with x hx using (hlt x hx.1 hx.2.le).le
  · exact (hlt x h hx.2).le

/-- **Cauchy's formula for the contour of Section 5.** If `F` is holomorphic outside of the contour
and on it, and tends to `0` at infinity there, then for every `s` outside of the contour
`(1/(2πi)) ∮ F(z)/(s - z) dz = F(s)`, provided the integral converges absolutely. -/
theorem cauchy_curve (hY : IsContour Y) (hF : Outside Y F) (hF0 : VanishesOutside Y F)
    (hs : StrictlyOutside Y s) (hint : Integrable (curveFun Y fun z ↦ F z / (s - z))) :
    ∫ x, curveFun Y (fun z ↦ F z / (s - z)) x = 2 * Real.pi * I * F s := by
  have hYc := hY.continuous
  -- `Y` is bounded on every half-line to the right
  have hbdd : ∀ A : ℝ, ∃ B, ∀ x ≥ A, Y x ≤ B := fun A ↦ by
    obtain ⟨c, hc⟩ := hY.right
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := A) (b := c)).bddAbove_image hYc.continuousOn
    refine ⟨max B 0, fun x hx ↦ ?_⟩
    rcases le_total c x with h | h
    · rw [hc x h]; exact le_max_right _ _
    · exact (hB (mem_image_of_mem _ ⟨hx, h⟩)).trans (le_max_left _ _)
  obtain ⟨B₀, hB₀⟩ := hbdd 0
  have hB₀' : 0 ≤ B₀ := (hY.nonneg 0).trans (hB₀ 0 le_rfl)
  have hbox : ∀ n : ℕ, ∃ a, -(n + B₀ + 1) ≤ a ∧ a ≤ 0 ∧
      ((n : ℝ) + B₀ + 1 ≤ -a ∨ n + B₀ + 1 ≤ Y a) ∧ ∀ x ∈ Icc a 0, Y x ≤ n + B₀ + 1 := fun n ↦
    exists_left hY (by positivity)
      (by have := hB₀ 0 le_rfl; have := n.cast_nonneg (α := ℝ); linarith)
  choose a ha1 ha2 ha3 ha4 using hbox
  have hM : Tendsto (fun n : ℕ ↦ (n : ℝ) + B₀ + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have ha : Tendsto a atTop atBot := by
    refine tendsto_atBot.2 fun A ↦ ?_
    obtain ⟨B, hB⟩ := hbdd A
    filter_upwards [hM.eventually_gt_atTop (max B (-A))] with n hn
    by_contra h
    have h1 := not_le.1 h
    rcases ha3 n with h2 | h2
    · linarith [le_max_right B (-A)]
    · linarith [hB (a n) h1.le, le_max_left B (-A)]
  have hb : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + B₀ + 1)) atTop atTop :=
    hM.const_mul_atTop two_pos
  have hlim := intervalIntegral_tendsto_integral hint ha hb
  refine tendsto_nhds_unique hlim ?_
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨R, hR⟩ := hF0 (ε / 56) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hM.eventually_gt_atTop
    (max (max R (2 * ‖s‖)) (max 0 0)))
  have ha' := ha.eventually_lt_atBot s.re
  obtain ⟨N', hN'⟩ := eventually_atTop.1 ha'
  refine ⟨max N N', fun n hn ↦ ?_⟩
  have h1 := hN n ((le_max_left _ _).trans hn.le)
  have h2 := hN' n ((le_max_right _ _).trans hn.le)
  set M := (n : ℝ) + B₀ + 1
  have hM0 : 0 < M := by
    have := n.cast_nonneg (α := ℝ); positivity
  have h3 : 2 * ‖s‖ < M := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt h1
  have h4 : R < M := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt h1
  have h5 := (Complex.abs_re_le_norm s)
  have h6 := (Complex.abs_im_le_norm s)
  have h7 : ∀ x ∈ Icc (a n) (2 * M), Y x ≤ 2 * M := fun x hx ↦ by
    rcases le_total x 0 with h | h
    · linarith [ha4 n x ⟨hx.1, h⟩]
    · have := hB₀ x h; have := n.cast_nonneg (α := ℝ); simp only [M]; linarith
  rw [cauchy_truncated hY hF hs h2 (by linarith [le_abs_self s.re]) (by linarith) h7, dist_eq_norm,
    sub_sub_cancel_left, norm_neg]
  refine (norm_remainder_le hY hM0 (by linarith) (ha1 n) (ha2 n) (ha3 n) h7
    fun x y hxy hz ↦ hR x y hxy (h4.le.trans hz)).trans_lt ?_
  linarith

end ErgodicLaplace
