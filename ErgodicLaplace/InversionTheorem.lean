/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Inversion
import ErgodicLaplace.Lemma51
import ErgodicLaplace.Contour
import ErgodicLaplace.Periodic

/-!
# Section 5: Theorem 5.2, the inversion formula

`contour m v c` describes the curve `Re_m(z) = c` of the paper: it consists of the points
`x ± i Y(x)`. For a function `F` that is holomorphic on `Re_m(z) ≥ c` and tends to `0` at infinity
there, let `f` be its Bromwich integral over the curve. We prove `L{f}(s) = F(s)` in these cases.

## Main statements

* `theorem_5_2_periodic`: the time scale is periodic, and `(1 + |z|) ^ J F(z)` is absolutely
  integrable on the curve, where `J` is the number of jumps in a period without its last maximal
  interval.
* `theorem_5_2_regular`: the time scale is regular, its intervals finally have exactly their
  asymptotic lengths, and `(1 + |z|) ^ J F(z)` is absolutely integrable for every `J`.
* `theorem_5_2_discrete`: the time scale is regular and discrete. Then the curve is compact, and no
  integrability condition is needed.

In all cases the Laplace integral converges absolutely, `f` is continuous on the time scale and is
of exponential order. The paper asks for no weight `(1 + |z|) ^ J`; `Counterexample.lean` shows that
the theorem fails without it.
-/

open Set Filter Topology MeasureTheory

open Complex (I)

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW
open BPCh3 (IsT0 HasLaplace laplaceKernel)

variable {ι : Type*} [Fintype ι] {m : ι → ℝ × Bool} {v : ι → ℝ} {l : ℕ → ι} {T : TimeScale}

/-! ### The curve `Re_m(z) = c` -/

/-- The curve `Re_m(z) = c` is `|y| = Y(x)` with `Y = contour m v c`. -/
noncomputable def contour (m : ι → ℝ × Bool) (v : ι → ℝ) (c : ℝ) : ℝ → ℝ :=
  height (fun k : Scattered m ↦ (m k).1) (intervalRate m v) (fun k ↦ v k)
    (profile (fun k : Scattered m ↦ (m k).1) (intervalRate m v) (fun k ↦ v k) c 0)

theorem growth_le_growth_iff (z w : ℂ) : growth m v z ≤ growth m v w ↔
    profile (fun k : Scattered m ↦ (m k).1) (intervalRate m v) (fun k ↦ v k) z.re z.im ≤
      profile (fun k : Scattered m ↦ (m k).1) (intervalRate m v) (fun k ↦ v k) w.re w.im := by
  rw [← growth_sq, ← growth_sq]
  exact (pow_le_pow_iff_left₀ (growth_nonneg _ _ _) (growth_nonneg _ _ _) two_ne_zero).symm

theorem re_add (x y : ℝ) : (x + y * I : ℂ).re = x := by simp
theorem im_add (x y : ℝ) : (x + y * I : ℂ).im = y := by simp

section Curve

variable (hm : ∀ k, 0 < (m k).1) (hv : ∀ k, 0 < v k) {c : ℝ} (hc : 0 ≤ c)

include hm hv

include hc in
theorem isContour_contour [Nonempty (Scattered m)] : IsContour (contour m v c) where
  sqrtAnalytic x := sqrtAnalyticAt_height (fun k : Scattered m ↦ hm k) (fun k ↦ hv k)
    (intervalRate_nonneg hm hv) (profile_level_pos (fun k : Scattered m ↦ hm k) hc) x
  nonneg x := height_nonneg x
  right := by
    have h : ∀ x > c, contour m v c x = 0 := fun x hx ↦ by
      have h1 := profile_lt_of_lt (m := fun k : Scattered m ↦ (m k).1) (A := intervalRate m v)
        (d := fun k : Scattered m ↦ v k) (fun k ↦ hm k) (fun k ↦ hv k)
        (intervalRate_nonneg hm hv) hc hx
      exact height_eq_zero (d := fun k : Scattered m ↦ v k) (fun k ↦ hv k) h1
    exact ⟨c + 1, fun x hx ↦ h x (by linarith)⟩

/-- The points outside of the curve and on it are those with `Re_m(z) ≥ c`. -/
theorem growth_le_of_outside [Nonempty (Scattered m)] {x y : ℝ} (h : contour m v c x ≤ |y|) :
    growth m v c ≤ growth m v (x + y * I) := by
  rw [growth_le_growth_iff, re_add, im_add, Complex.ofReal_re, Complex.ofReal_im]
  exact le_profile_of_height_le (fun k : Scattered m ↦ hm k) (fun k ↦ hv k)
    (intervalRate_nonneg hm hv) h

/-- On the support, the points `x ± i Y(x)` are on the curve. -/
theorem growth_eq_of_supp [Nonempty (Scattered m)] {x y : ℝ} (hx : x ∈ supp (contour m v c))
    (hy : |y| = contour m v c x) : growth m v (x + y * I) = growth m v c := by
  have h1 : profile (fun k : Scattered m ↦ (m k).1) (intervalRate m v) (fun k ↦ v k) x 0 ≤
      profile (fun k : Scattered m ↦ (m k).1) (intervalRate m v) (fun k ↦ v k) c 0 := by
    by_contra! h
    refine hx ?_
    have h2 := (continuous_profile_left (m := fun k : Scattered m ↦ (m k).1)
      (A := intervalRate m v) (d := fun k ↦ v k) (fun k ↦ hv k)
      0).continuousAt.eventually_const_lt h
    filter_upwards [h2] with u hu using
      height_eq_zero (d := fun k : Scattered m ↦ v k) (fun k ↦ hv k) hu
  refine le_antisymm ?_ (growth_le_of_outside hm hv hy.ge)
  rw [growth_le_growth_iff, re_add, im_add, Complex.ofReal_re, Complex.ofReal_im]
  exact (profile_le_iff (fun k : Scattered m ↦ hm k) (fun k ↦ hv k)
    (intervalRate_nonneg hm hv) h1 y).2 hy.le

theorem strictlyOutside_of_mem [Nonempty (Scattered m)] {s : ℂ} (hs : s ∈ component m v c) :
    StrictlyOutside (contour m v c) s := by
  have hs' : profile (fun k : Scattered m ↦ (m k).1) (intervalRate m v) (fun k ↦ v k) c 0 <
      profile (fun k : Scattered m ↦ (m k).1) (intervalRate m v) (fun k ↦ v k) s.re s.im := by
    have : ¬growth m v s ≤ growth m v c := not_le.2 hs
    rwa [growth_le_growth_iff, not_le, Complex.ofReal_re, Complex.ofReal_im] at this
  rcases le_or_gt (profile (fun k : Scattered m ↦ (m k).1) (intervalRate m v) (fun k ↦ v k) s.re 0)
    (profile (fun k : Scattered m ↦ (m k).1) (intervalRate m v) (fun k ↦ v k) c 0) with h | h
  · left
    by_contra! h1
    exact absurd ((profile_le_iff (fun k : Scattered m ↦ hm k) (fun k ↦ hv k)
      (intervalRate_nonneg hm hv) h _).2 h1) (not_le.2 hs')
  · right
    have h2 := (continuous_profile_left (m := fun k : Scattered m ↦ (m k).1)
      (A := intervalRate m v) (d := fun k ↦ v k) (fun k ↦ hv k)
      0).continuousAt.eventually_const_lt h
    filter_upwards [h2] with u hu using
      height_eq_zero (d := fun k : Scattered m ↦ v k) (fun k ↦ hv k) hu

end Curve

/-! ### The theorem for a given bound of Lemma 5.1 -/

theorem continuous_comp_curve {Y : ℝ → ℝ} {F : ℂ → ℂ} (hF : Outside Y F) {W : ℝ → ℝ}
    (hW : Continuous W) (hWY : ∀ x, Y x ≤ |W x|) : Continuous fun x : ℝ ↦ F (x + W x * I) :=
  continuous_iff_continuousAt.2 fun x ↦ ContinuousAt.comp_of_eq (hF x (W x) (hWY x)).continuousAt
    (by fun_prop : ContinuousAt (fun x : ℝ ↦ (x + W x * I : ℂ)) x) rfl

/-- The Bromwich integral is of exponential order. -/
theorem norm_bromwich_le {Y : ℝ → ℝ} (hY : IsContour Y) {F : ℂ → ℂ} {B : ℝ → ℝ} {E t : ℝ}
    (hB : IntegrableOn (fun x ↦ B x * curveNorm Y F x) (supp Y))
    (hBE : ∀ x ∈ supp Y, Y x ≠ 0 →
      ‖T.deltaExp (fun _ ↦ (x + (-Y x : ℝ) * I : ℂ)) t 0‖ ≤ B x * E ∧
      ‖T.deltaExp (fun _ ↦ (x + Y x * I : ℂ)) t 0‖ ≤ B x * E) :
    ‖bromwich T Y F t‖ ≤ ‖(2 * Real.pi * I : ℂ)⁻¹‖ *
      (∫ x in supp Y, B x * curveNorm Y F x) * E := by
  rw [bromwich, norm_mul, ← integral_curveFun_supp, mul_assoc ‖_‖, ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine norm_integral_le_of_norm_le (hB.mul_const E) ?_
  filter_upwards [ae_restrict_of_ae
      ((SqrtAnalyticAt.countable_zero hY.sqrtAnalytic).ae_notMem volume),
    ae_restrict_mem (isClosed_supp Y).measurableSet] with x hx hxD
  have hYx : Y x ≠ 0 := fun h ↦ hxD (not_not.1 hx h)
  obtain ⟨b1, b2⟩ := hBE x hxD hYx
  refine (norm_curveFun_le (F := F) (h := fun z ↦ T.deltaExp (fun _ ↦ z) t 0) b1 b2).trans
    (le_of_eq ?_)
  ring

theorem aestronglyMeasurable_curveFun_exp (T : TimeScale) {Y : ℝ → ℝ} (hY : IsContour Y)
    {F : ℂ → ℂ} (hF : Outside Y F) {t : ℝ} (ht : 0 ≤ t) (μ : Measure ℝ) :
    AEStronglyMeasurable (curveFun Y fun z ↦ T.deltaExp (fun _ ↦ z) t 0 * F z) μ := by
  obtain ⟨e, he, he'⟩ := exists_measurable_deltaExp T
  have hYc := hY.continuous
  have hYm := hYc.measurable
  have hd : Measurable (deriv Y) := measurable_deriv Y
  have m1 := (continuous_comp_curve hF hYc.neg fun x ↦ by
    rw [Pi.neg_apply, abs_neg, abs_of_nonneg (hY.nonneg x)]).measurable
  have m2 := (continuous_comp_curve hF hYc fun x ↦ (abs_of_nonneg (hY.nonneg x)).ge).measurable
  have : curveFun Y (fun z ↦ T.deltaExp (fun _ ↦ z) t 0 * F z) = fun x ↦
      (e ((x + (-Y x : ℝ) * I : ℂ), t) * F (x + (-Y x : ℝ) * I)) * (1 + (-deriv Y x : ℝ) * I) -
      (e ((x + Y x * I : ℂ), t) * F (x + Y x * I)) * (1 + deriv Y x * I) := by
    funext x; simp only [curveFun, he' _ _ ht]
  rw [this]
  refine Measurable.aestronglyMeasurable (Measurable.sub ?_ ?_)
  · exact ((he.comp (by fun_prop)).mul m1).mul (by fun_prop)
  · exact ((he.comp (by fun_prop)).mul m2).mul (by fun_prop)

/-- The Bromwich integral is continuous on the time scale. -/
theorem continuousOn_bromwich {Y : ℝ → ℝ} (hT0 : (0 : ℝ) ∈ T) (hY : IsContour Y) {F : ℂ → ℂ}
    (hF : Outside Y F) {B E : ℝ → ℝ} (hB0 : ∀ x, 0 ≤ B x)
    (hE : ContinuousOn E T)
    (hB : IntegrableOn (fun x ↦ B x * curveNorm Y F x) (supp Y))
    (hBE : ∀ x ∈ supp Y, Y x ≠ 0 → ∀ t ∈ T, 0 ≤ t →
      ‖T.deltaExp (fun _ ↦ (x + (-Y x : ℝ) * I : ℂ)) t 0‖ ≤ B x * E t ∧
      ‖T.deltaExp (fun _ ↦ (x + Y x * I : ℂ)) t 0‖ ≤ B x * E t) :
    ContinuousOn (bromwich T Y F) ((T : Set ℝ) ∩ Ici 0) := by
  intro t₀ ht₀
  have hae : ∀ᵐ x ∂volume.restrict (supp Y), x ∈ supp Y ∧ Y x ≠ 0 := by
    filter_upwards [ae_restrict_of_ae
        ((SqrtAnalyticAt.countable_zero hY.sqrtAnalytic).ae_notMem volume),
      ae_restrict_mem (isClosed_supp Y).measurableSet] with x hx hxD
    exact ⟨hxD, fun h ↦ hxD (not_not.1 hx h)⟩
  unfold bromwich
  simp only [← integral_curveFun_supp]
  refine ContinuousWithinAt.mul continuousWithinAt_const ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ B x * curveNorm Y F x * (E t₀ + 1)) ?_ ?_ (hB.mul_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact aestronglyMeasurable_curveFun_exp T hY hF ht.2 _
  · have h1 : ∀ᶠ t in 𝓝[(T : Set ℝ) ∩ Ici 0] t₀, E t < E t₀ + 1 :=
      ((hE t₀ ht₀.1).mono inter_subset_left).eventually_lt_const (by linarith)
    filter_upwards [self_mem_nhdsWithin, h1] with t ht h1
    filter_upwards [hae] with x hx
    obtain ⟨b1, b2⟩ := hBE x hx.1 hx.2 t ht.1 ht.2
    have b3 := norm_curveFun_le (F := F) (h := fun z ↦ T.deltaExp (fun _ ↦ z) t 0) b1 b2
    have hn : 0 ≤ curveNorm Y F x := by unfold curveNorm; positivity
    refine b3.trans ?_
    have hB1 := hB0 x
    calc _ ≤ B x * (E t₀ + 1) * curveNorm Y F x := by gcongr
      _ = _ := by ring
  · filter_upwards [hae] with x hx
    have hc : ∀ y : ℝ, y ≠ 0 → ContinuousWithinAt
        (fun t ↦ T.deltaExp (fun _ ↦ (x + y * I : ℂ)) t 0) ((T : Set ℝ) ∩ Ici 0) t₀ := fun y hy ↦
      (T.continuousOn_deltaExp (isRegressive_of_im_ne_zero (by simpa using hy)) hT0 t₀
        ht₀.1).mono inter_subset_left
    unfold curveFun
    exact (((hc _ (neg_ne_zero.2 hx.2)).mul continuousWithinAt_const).mul
      continuousWithinAt_const).sub (((hc _ hx.2).mul continuousWithinAt_const).mul
      continuousWithinAt_const)

/-- The conclusion of Theorem 5.2 for one `s`. -/
structure Inverts (T : TimeScale) (f : ℝ → ℂ) (F : ℂ → ℂ) (s : ℂ) : Prop where
  /-- The Laplace integral converges absolutely. -/
  convergesAbs : ConvergesAbs T f s
  /-- **(5.3)**: `L{f}(s) = F(s)`. -/
  hasLaplace : HasLaplace T f s (F s)

/-- The hypotheses on `F` in Theorem 5.2 without the integrability condition: `F` is holomorphic on
`Re_m(z) ≥ c`, and tends to `0` there uniformly as `|z| → ∞`. -/
structure Admissible (m : ι → ℝ × Bool) (v : ι → ℝ) (c : ℝ) (F : ℂ → ℂ) : Prop where
  analytic : ∀ z, growth m v c ≤ growth m v z → AnalyticAt ℂ F z
  vanishes : ∀ ε > 0, ∃ M, ∀ z, growth m v c ≤ growth m v z → M ≤ ‖z‖ → ‖F z‖ ≤ ε

/-- `(1 + |z|) ^ J F(z)` is absolutely integrable over the curve `Re_m(z) = c`. -/
def WeightedIntegrable (m : ι → ℝ × Bool) (v : ι → ℝ) (c : ℝ) (J : ℕ) (F : ℂ → ℂ) : Prop :=
  IntegrableOn (fun x : ℝ ↦ (1 + ‖(x + contour m v c x * I : ℂ)‖) ^ J *
    curveNorm (contour m v c) F x) (supp (contour m v c))

theorem norm_conj_point (x y : ℝ) : ‖(x + (-y : ℝ) * I : ℂ)‖ = ‖(x + y * I : ℂ)‖ := by
  rw [← Complex.norm_conj (x + y * I)]; congr 1; simp

section Bound

variable (hm : ∀ k, 0 < (m k).1) (hv : ∀ k, 0 < v k) {c c' : ℝ} (hc : 0 ≤ c)
  {F : ℂ → ℂ} (hF : Admissible m v c F) {J : ℕ} (hFi : WeightedIntegrable m v c J F) {C : ℝ}
  (hb : ∀ z : ℂ, growth m v z = growth m v c → z.im ≠ 0 → ∀ t ∈ T, 0 ≤ t →
    ‖T.deltaExp (fun _ ↦ z) t 0‖ ≤ C * (1 + ‖z‖) ^ J * ‖T.deltaExp (fun _ ↦ (c' : ℂ)) t 0‖)

include hm hv hc hb in
theorem bound_on_curve [Nonempty (Scattered m)] : ∀ x ∈ supp (contour m v c),
    contour m v c x ≠ 0 → ∀ t ∈ T, 0 ≤ t →
      ‖T.deltaExp (fun _ ↦ (x + (-contour m v c x : ℝ) * I : ℂ)) t 0‖ ≤
        C * (1 + ‖(x + contour m v c x * I : ℂ)‖) ^ J * ‖T.deltaExp (fun _ ↦ (c' : ℂ)) t 0‖ ∧
      ‖T.deltaExp (fun _ ↦ (x + contour m v c x * I : ℂ)) t 0‖ ≤
        C * (1 + ‖(x + contour m v c x * I : ℂ)‖) ^ J * ‖T.deltaExp (fun _ ↦ (c' : ℂ)) t 0‖ := by
  intro x hx hx0 t ht ht0
  have hn : |contour m v c x| = contour m v c x :=
    abs_of_nonneg ((isContour_contour hm hv hc).nonneg x)
  constructor
  · rw [← norm_conj_point]
    exact hb _ (growth_eq_of_supp hm hv hx (by rw [abs_neg, hn]))
      (by rw [im_add]; exact neg_ne_zero.2 hx0) t ht ht0
  · exact hb _ (growth_eq_of_supp hm hv hx hn) (by rwa [im_add]) t ht ht0

include hFi in
theorem weighted (C : ℝ) : IntegrableOn (fun x : ℝ ↦
    C * (1 + ‖(x + contour m v c x * I : ℂ)‖) ^ J * curveNorm (contour m v c) F x)
      (supp (contour m v c)) :=
  (Integrable.const_mul hFi C).congr (ae_of_all _ fun x ↦ by ring)

include hm hv hF in
theorem outside_contour [Nonempty (Scattered m)] : Outside (contour m v c) F := fun _ _ h ↦
  hF.analytic _ (growth_le_of_outside hm hv h)

include hm hv hc hF hFi hb in
/-- Theorem 5.2 for a time scale for which a bound as in Lemma 5.1 is known. -/
theorem inverts_of_bound [Nonempty (Scattered m)] (hT : Forward T) (hc' : 0 ≤ c') {s : ℂ}
    (hs : s ∈ component m v c) (hs' : s ∈ convRegion T c') :
    Inverts T (bromwich T (contour m v c) F) F s := by
  obtain ⟨hreg, hgap⟩ := mem_convRegion.1 hs'
  have hE : ConvergesAbs T (fun t ↦ T.deltaExp (fun _ ↦ (c' : ℂ)) t 0) s :=
    convergesAbs_of_gap hT hc' hreg hgap
      (BPCh3.isRdContinuous_deltaExp (isRegressive_ofReal hc') hT.zero_mem) (expOrder_self T c')
  have h := inversion_core hT (isContour_contour hm hv hc) (outside_contour hm hv hF)
    (fun ε hε ↦ by
      obtain ⟨M, hM⟩ := hF.vanishes ε hε
      exact ⟨M, fun x y hy hxy ↦ hM _ (growth_le_of_outside hm hv hy) hxy⟩)
    (strictlyOutside_of_mem hm hv hs) hreg
    (E := fun t ↦ ‖T.deltaExp (fun _ ↦ (c' : ℂ)) t 0‖)
    (bound_on_curve hm hv hc hb) (weighted hFi C)
    ((Integrable.norm hE).congr (ae_of_all _ fun t ↦ norm_mul _ _)) ?_
  · exact ⟨h.1, h.2⟩
  · obtain ⟨α, hα, h1⟩ := hgap
    have h2 : Tendsto (fun t ↦ Real.exp (-α * t)) (atTopT T) (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα))).mono_left
        inf_le_left
    refine squeeze_zero' (Eventually.of_forall fun t ↦ by positivity) ?_ h2
    filter_upwards [h1, PSW.eventually_mem_atTopT T, eventually_ge_atTopT T 1] with t h1 ht ht1
    rw [norm_ratio hT.zero_mem c' s ht (by linarith)]
    exact Real.exp_le_exp.2 (by nlinarith)

include hm hv hc hFi hb in
theorem expOrder_of_bound [Nonempty (Scattered m)] :
    ExpOrder T c' (bromwich T (contour m v c) F) :=
  ⟨_, fun t ht ht0 ↦ norm_bromwich_le (isContour_contour hm hv hc) (weighted hFi C)
    fun x hx hx0 ↦ bound_on_curve hm hv hc hb x hx hx0 t ht ht0⟩

include hm hv hc hF hFi hb in
theorem continuousOn_of_bound [Nonempty (Scattered m)] (hT0 : (0 : ℝ) ∈ T) (hC : 0 ≤ C)
    (hc' : 0 ≤ c') :
    ContinuousOn (bromwich T (contour m v c) F) ((T : Set ℝ) ∩ Ici 0) :=
  continuousOn_bromwich hT0 (isContour_contour hm hv hc) (outside_contour hm hv hF)
    (fun _ ↦ by positivity) (T.continuousOn_deltaExp (isRegressive_ofReal hc') hT0).norm
    (weighted hFi C) (bound_on_curve hm hv hc hb)

end Bound

/-! ### Theorem 5.2 -/

omit [Fintype ι] in
theorem exists_scattered (D : Decomposition T) (h : Labelling D.g m l) :
    Nonempty (Scattered m) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h 1 one_pos)
  cases hs : D.star N
  · exact ⟨⟨l N, (hN N le_rfl).2.symm.trans hs⟩⟩
  · exact ⟨⟨l (N + 1), (hN (N + 1) (by omega)).2.symm.trans (D.maximal N hs)⟩⟩

theorem isRdContinuous_of_continuousOn_inter (hT : IsT0 T) {f : ℝ → ℂ}
    (h : ContinuousOn f ((T : Set ℝ) ∩ Ici 0)) : T.IsRdContinuous f :=
  TimeScale.IsRdContinuous.of_continuousOn (h.mono fun t ht ↦ ⟨ht, hT.nonneg t ht⟩)

/-- **Theorem 5.2 for periodic time scales.** Let `d k` be the number of maximal intervals with
extended graininess `m k` in a period of length `K`. Let `F` be holomorphic on `Re_m(z) ≥ c` and tend
to `0` at infinity there, and let `(1 + |z|) ^ J F(z)` be absolutely integrable over the curve, where
`J` is the number of jumps among the first `K - 1` maximal intervals. Then the Bromwich integral
`f` has the Laplace transform `F` on the region `Re_m(s) > c`. It is rd-continuous and of
exponential order `c`. -/
theorem theorem_5_2_periodic [DecidableEq ι] (hT : IsT0 T) (D : Decomposition T) (h0 : D.t 0 = 0)
    (hl : ∀ n, D.g n = m (l n)) (hm : ∀ k, 0 < (m k).1) {K : ℕ} (hK : 0 < K)
    (hper : ∀ i, l (i + K) = l i) {d : ι → ℕ} (hd : ∀ k, cnt l K k = d k) (hpos : ∀ k, 0 < d k)
    {c : ℝ} (hc : 0 ≤ c) {F : ℂ → ℂ} (hF : Admissible m (fun k ↦ (d k : ℝ)) c F)
    (hFi : WeightedIntegrable m (fun k ↦ (d k : ℝ)) c
      ((Finset.range (K - 1)).filter fun i ↦ (m (l i)).2 = false).card F) :
    (∀ s ∈ component m (fun k ↦ (d k : ℝ)) c,
      Inverts T (bromwich T (contour m (fun k ↦ (d k : ℝ)) c) F) F s) ∧
    T.IsRdContinuous (bromwich T (contour m (fun k ↦ (d k : ℝ)) c) F) ∧
    ExpOrder T c (bromwich T (contour m (fun k ↦ (d k : ℝ)) c) F) := by
  have hne : Nonempty (Scattered m) := exists_scattered (l := l) D fun ε hε ↦
    Eventually.of_forall fun n ↦ by rw [hl]; exact ⟨by simpa using hε, rfl⟩
  have hpos' : ∀ k, (0 : ℝ) < d k := fun k ↦ by exact_mod_cast hpos k
  obtain ⟨C, hC, hb⟩ := lemma_5_1_periodic D h0 hl hm hK hper hd hpos hc
  refine ⟨fun s hs ↦ inverts_of_bound hm hpos' hc hF hFi hb (forward hT) hc hs ?_,
    isRdContinuous_of_continuousOn_inter hT
      (continuousOn_of_bound hm hpos' hc hF hFi hb hT.zero_mem hC hc),
    expOrder_of_bound hm hpos' hc hFi hb⟩
  rwa [periodic_region hT D h0 hl hm hK hper hd hpos hc]

theorem hilgerRealPart_sub_le {c c' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') (t : ℝ) :
    hilgerRealPart T (fun _ ↦ (c' : ℂ)) t ≤ hilgerRealPart T (fun _ ↦ (c : ℂ)) t + (c' - c) := by
  have hμ := T.mu_nonneg t
  unfold hilgerRealPart
  rcases hμ.eq_or_lt with h | h
  · simp [← h]
  · rw [logRate_of_ne_zero h.ne', logRate_of_ne_zero h.ne', div_add' _ _ _ h.ne']
    refine div_le_div_of_nonneg_right ?_ hμ
    have e : ∀ a : ℝ, 0 ≤ a → ‖1 + (T.μ t : ℂ) * (a : ℂ)‖ = 1 + T.μ t * a := fun a ha ↦ by
      have h1 : (1 : ℂ) + (T.μ t : ℂ) * (a : ℂ) = ((1 + T.μ t * a : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hc' := hc.trans hcc
    have p1 : 0 < 1 + T.μ t * c := by positivity
    have p2 : 0 < 1 + T.μ t * c' := by positivity
    rw [e c hc, e c' hc', ← sub_le_iff_le_add', ← Real.log_div p2.ne' p1.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one p1.ne', div_le_iff₀ p1]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hcc) hμ) (mul_nonneg hμ hc)]

/-- The solution set of (2.1) does not jump if `c` grows. -/
theorem exists_mem_convRegion (hT0 : (0 : ℝ) ∈ T) {c : ℝ} (hc : 0 ≤ c) {s : ℂ}
    (hs : s ∈ convRegion T c) : ∃ c' > c, s ∈ convRegion T c' := by
  obtain ⟨hreg, α, hα, h⟩ := mem_convRegion.1 hs
  refine ⟨c + α / 2, by linarith, mem_convRegion.2 ⟨hreg, α / 2, by positivity, ?_⟩⟩
  filter_upwards [h, PSW.eventually_mem_atTopT T, eventually_ge_atTopT T 1] with t h1 ht ht1
  have hrd := fun a : ℝ ↦ isRdContinuous_hilgerRealPart (isRdContinuous_const T (a : ℂ))
  have h2 := T.deltaIntegral_mono (hrd (c + α / 2))
    ((hrd c).add (isRdContinuous_const T (α / 2))) hT0 ht (by linarith)
    fun u _ ↦ (hilgerRealPart_sub_le hc (by linarith) u).trans (by simp)
  have h3 : T.deltaIntegral (fun u ↦ hilgerRealPart T (fun _ ↦ (c : ℂ)) u + α / 2) 0 t =
      T.deltaIntegral (hilgerRealPart T fun _ ↦ (c : ℂ)) 0 t + t * (α / 2) := by
    rw [T.deltaIntegral_add (hrd c) (isRdContinuous_const T _) hT0 ht,
      T.deltaIntegral_const hT0 ht, sub_zero, smul_eq_mul]
  have ht0 : 0 < t := by linarith
  rw [h3] at h2
  rw [gap_eq, gapIntegral, inv_mul_le_iff₀ ht0] at h1 ⊢
  linarith

variable {K : ℕ} {S : ℝ × Bool → Set ℕ} {d : ℝ × Bool → ℕ}

/-- **Theorem 5.2 for regular time scales.** The lengths of the intervals must finally be equal to
their asymptotic values, and `F` must decrease on the curve faster than every power of `|z|` in the
mean. -/
theorem theorem_5_2_regular (hT : IsT0 T) (D : Decomposition T) (h0 : D.t 0 = 0)
    (hreg : RegularData D.g K S d) (hbdd : ∃ C, ∀ n, D.s n ≤ C) [Fintype (asymptotic D.g)]
    (hpos : ∀ m ∈ asymptotic D.g, 0 < m.1)
    (hint : ∀ᶠ n in atTop, D.star n = true → D.g n ∈ asymptotic D.g) {c : ℝ} (hc : 0 ≤ c)
    {F : ℂ → ℂ}
    (hF : Admissible (Subtype.val : asymptotic D.g → ℝ × Bool) (fun k ↦ (d k : ℝ)) c F)
    (hFi : ∀ J, WeightedIntegrable (Subtype.val : asymptotic D.g → ℝ × Bool)
      (fun k ↦ (d k : ℝ)) c J F) :
    let f := bromwich T (contour (Subtype.val : asymptotic D.g → ℝ × Bool)
      (fun k ↦ (d k : ℝ)) c) F
    (∀ s ∈ convRegion T c, Inverts T f F s) ∧ T.IsRdContinuous f ∧
      ∀ c' > c, ExpOrder T c' f := by
  classical
  intro f
  have hbdd' : ∃ C, ∀ n, |(D.g n).1| ≤ C := by
    obtain ⟨C, hC⟩ := hbdd
    exact ⟨C, fun n ↦ (abs_of_pos (D.s_pos n)).le.trans (hC n)⟩
  obtain ⟨l, hl, hlS⟩ := exists_labelling hbdd' hreg.maximal
  have hm : ∀ k : asymptotic D.g, 0 < (k : ℝ × Bool).1 := fun k ↦ hpos _ k.2
  have hd : ∀ k : asymptotic D.g, 0 < d k := fun k ↦ hreg.d_pos k.2
  have hd' : ∀ k : asymptotic D.g, (0 : ℝ) < d k := fun k ↦ by exact_mod_cast hd k
  have hne : Nonempty (Scattered (Subtype.val : asymptotic D.g → ℝ × Bool)) :=
    exists_scattered D hl
  -- the labels occur equally often in all cycles but finitely many
  have hcnt : ∀ᶠ q in atTop, ∀ k : asymptotic D.g, cycleCount {i | l i = k} K q = d k := by
    refine eventually_all.2 fun k ↦ ?_
    obtain ⟨N₁, hN₁⟩ := (hlS k).1.bddAbove
    obtain ⟨N₂, hN₂⟩ := (hlS k).2.bddAbove
    filter_upwards [eventually_gt_atTop (max N₁ N₂)] with q hq
    rw [← hreg.count k k.2 q]
    unfold cycleCount
    refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
    simp only [Finset.mem_filter]
    refine and_congr_right fun hi ↦ ?_
    have h1 : q ≤ i := by
      have := (Finset.mem_Ico.1 hi).1
      nlinarith [hreg.pos]
    have h2 := max_lt_iff.1 hq
    constructor
    · intro h3; by_contra h4
      have := hN₁ ⟨h3, h4⟩; omega
    · intro h3; by_contra h4
      have := hN₂ ⟨h3, h4⟩; omega
  -- the lengths of the intervals are those of the labels
  have hint' : ∀ᶠ n in atTop, D.star n = true → D.g n = (l n : ℝ × Bool) := by
    choose ε hε hiso using fun k : asymptotic D.g ↦
      exists_isolating (asymptotic D.g).toFinite (k : ℝ × Bool)
    have h1 : ∀ᶠ n in atTop, ∀ k : asymptotic D.g, Near (ε k) (D.g n) (l n) :=
      eventually_all.2 fun k ↦ hl (ε k) (hε k)
    filter_upwards [hint, h1] with n h2 h3 hs
    exact hiso (l n) _ (h2 hs) (h3 (l n)).1.le (h3 (l n)).2
  have key : ∀ c' > c, ∃ C, 0 ≤ C ∧ ∃ J : ℕ, ∀ z : ℂ,
      growth (Subtype.val : asymptotic D.g → ℝ × Bool) (fun k ↦ (d k : ℝ)) z =
        growth (Subtype.val : asymptotic D.g → ℝ × Bool) (fun k ↦ (d k : ℝ)) c → z.im ≠ 0 →
      ∀ t ∈ T, 0 ≤ t → ‖T.deltaExp (fun _ ↦ z) t 0‖ ≤
        C * (1 + ‖z‖) ^ J * ‖T.deltaExp (fun _ ↦ (c' : ℂ)) t 0‖ := fun c' hcc ↦
    lemma_5_1_regular (d := fun k : asymptotic D.g ↦ d k) D h0 hl hint' hbdd hm hreg.pos hcnt hd
      hc hcc
  refine ⟨fun s hs ↦ ?_, ?_, fun c' hcc ↦ ?_⟩
  · obtain ⟨c', hcc, hs'⟩ := exists_mem_convRegion hT.zero_mem hc hs
    obtain ⟨C, -, J, hb⟩ := key c' hcc
    rw [section_3_regular D h0 hreg hbdd hpos hc] at hs
    exact inverts_of_bound hm hd' hc hF (hFi J) hb (forward hT) (hc.trans hcc.le) hs.2 hs'
  · obtain ⟨C, hC, J, hb⟩ := key (c + 1) (by linarith)
    exact isRdContinuous_of_continuousOn_inter hT
      (continuousOn_of_bound hm hd' hc hF (hFi J) hb hT.zero_mem hC (by linarith))
  · obtain ⟨C, -, J, hb⟩ := key c' hcc
    exact expOrder_of_bound hm hd' hc (hFi J) hb

/-! ### Discrete time scales -/

/-- If there are no intervals, the curve is bounded. -/
theorem exists_curve_bound [Nonempty ι] (hdisc : ∀ k, (m k).2 = false) (hm : ∀ k, 0 < (m k).1)
    (hv : ∀ k, 0 < v k) {c : ℝ} (hc : 0 ≤ c) :
    ∃ M, ∀ z : ℂ, growth m v z = growth m v c → ‖z‖ ≤ M := by
  refine ⟨c + ∑ k, 2 / (m k).1, fun z hz ↦ ?_⟩
  by_contra! h
  refine hz.not_gt ?_
  rw [growth_scattered hdisc, growth_scattered hdisc]
  have key : ∀ k, ‖1 + ((m k).1 : ℂ) * (c : ℂ)‖ < ‖1 + ((m k).1 : ℂ) * z‖ := fun k ↦ by
    have h1 : 2 / (m k).1 ≤ ∑ k, 2 / (m k).1 :=
      Finset.single_le_sum (f := fun k ↦ 2 / (m k).1) (fun k _ ↦ div_nonneg zero_le_two (hm k).le)
        (Finset.mem_univ k)
    have h2 : (m k).1 * (c + 2 / (m k).1) < (m k).1 * ‖z‖ :=
      mul_lt_mul_of_pos_left (by linarith) (hm k)
    rw [mul_add, mul_div_cancel₀ _ (hm k).ne'] at h2
    have h3 := norm_sub_le (1 + ((m k).1 : ℂ) * z) 1
    rw [add_sub_cancel_left, norm_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hm k).le] at h3
    have h4 := norm_add_le (1 : ℂ) (((m k).1 : ℂ) * (c : ℂ))
    rw [norm_one, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hm k).le,
      Real.norm_of_nonneg hc] at h4
    linarith
  refine Finset.prod_lt_prod_of_nonempty₀ (fun k _ ↦ ?_)
    (fun k _ ↦ Real.rpow_lt_rpow (norm_nonneg _) (key k) (hv k)) Finset.univ_nonempty
  exact Real.rpow_pos_of_pos (norm_pos_iff.2
    (asympRegressive_ofReal hc hm k (hdisc k))) _

/-- All integrability conditions hold on bounded parts of the curve. -/
theorem integrableOn_weight {Y : ℝ → ℝ} (hY : IsContour Y) {F : ℂ → ℂ} (hF : Outside Y F) (J : ℕ)
    (a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (1 + ‖(x + Y x * I : ℂ)‖) ^ J * curveNorm Y F x) (uIcc a b) := by
  have hYc := hY.continuous
  have h1 : IntervalIntegrable (fun x ↦ 1 + |deriv Y x|) volume a b :=
    intervalIntegrable_const.add (SqrtAnalyticAt.intervalIntegrable hY.sqrtAnalytic _ _).abs
  have c1 := continuous_comp_curve hF hYc.neg fun x ↦ by
    rw [Pi.neg_apply, abs_neg, abs_of_nonneg (hY.nonneg x)]
  have c2 := continuous_comp_curve hF hYc fun x ↦ (abs_of_nonneg (hY.nonneg x)).ge
  have c3 : Continuous fun x : ℝ ↦ (1 + ‖(x + Y x * I : ℂ)‖) ^ J *
      (‖F (x + (-Y x : ℝ) * I)‖ + ‖F (x + Y x * I)‖) :=
    (by fun_prop : Continuous fun x : ℝ ↦ (1 + ‖(x + Y x * I : ℂ)‖) ^ J).mul
      (c1.norm.add c2.norm)
  have h2 := h1.continuousOn_mul c3.continuousOn
  rw [intervalIntegrable_iff'] at h2
  exact h2.congr (ae_of_all _ fun x ↦ by simp only [curveNorm]; ring)

/-- On a bounded curve all integrability conditions hold. -/
theorem weightedIntegrable_of_discrete [Nonempty (Scattered m)] (hdisc : ∀ k, (m k).2 = false)
    (hm : ∀ k, 0 < (m k).1) (hv : ∀ k, 0 < v k) {c : ℝ} (hc : 0 ≤ c) {F : ℂ → ℂ}
    (hF : Admissible m v c F) (J : ℕ) : WeightedIntegrable m v c J F := by
  have : Nonempty ι := ⟨(Classical.arbitrary (Scattered m)).1⟩
  obtain ⟨M, hM⟩ := exists_curve_bound hdisc hm hv hc
  have hY := isContour_contour hm hv hc
  refine (integrableOn_weight hY (outside_contour hm hv hF) J (-|M|) |M|).mono_set fun x hx ↦ ?_
  have h1 := (Complex.abs_re_le_norm _).trans (hM _ (growth_eq_of_supp hm hv hx
    (abs_of_nonneg (hY.nonneg x))))
  rw [re_add] at h1
  rw [uIcc_of_le (by linarith [abs_nonneg M])]
  exact abs_le.1 (h1.trans (le_abs_self M))

/-- **Theorem 5.2 for discrete regular time scales**, with no integrability condition. -/
theorem theorem_5_2_discrete (hT : IsT0 T) (D : Decomposition T) (h0 : D.t 0 = 0)
    (hdisc : ∀ n, D.star n = false)
    (hreg : RegularData D.g K S d) (hbdd : ∃ C, ∀ n, D.s n ≤ C) [Fintype (asymptotic D.g)]
    (hpos : ∀ m ∈ asymptotic D.g, 0 < m.1) {c : ℝ} (hc : 0 ≤ c) {F : ℂ → ℂ}
    (hF : Admissible (Subtype.val : asymptotic D.g → ℝ × Bool) (fun k ↦ (d k : ℝ)) c F) :
    let f := bromwich T (contour (Subtype.val : asymptotic D.g → ℝ × Bool)
      (fun k ↦ (d k : ℝ)) c) F
    (∀ s ∈ convRegion T c, Inverts T f F s) ∧ T.IsRdContinuous f ∧
      ∀ c' > c, ExpOrder T c' f := by
  have hdisc' : ∀ k : asymptotic D.g, (k : ℝ × Bool).2 = false := fun k ↦ by
    obtain ⟨n, hn⟩ := (mem_asymptotic_iff.1 k.2 1 one_pos).exists
    exact hn.2.symm.trans (hdisc n)
  have hne : Nonempty (Scattered (Subtype.val : asymptotic D.g → ℝ × Bool)) := by
    classical
    obtain ⟨C, hC⟩ := hbdd
    obtain ⟨l, hl, -⟩ := exists_labelling (g := D.g)
      ⟨C, fun n ↦ (abs_of_pos (D.s_pos n)).le.trans (hC n)⟩ hreg.maximal
    exact exists_scattered D hl
  exact theorem_5_2_regular hT D h0 hreg hbdd hpos
    (Eventually.of_forall fun n h ↦ by simp [hdisc n] at h) hc hF
    (weightedIntegrable_of_discrete hdisc' (fun k ↦ hpos _ k.2)
      (fun k ↦ by exact_mod_cast hreg.d_pos k.2) hc hF)

end ErgodicLaplace
