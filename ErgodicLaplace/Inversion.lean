/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.CauchyFormula
import ErgodicLaplace.Region

/-!
# Section 5: the Bromwich integral and the interchange of integrals

## Main definitions

* `bromwich T Y F t`: the integral (5.2), `(1/(2πi)) ∮ e_z(t, 0) F(z) dz` over the contour given
  by `Y`.

## Main statements

* `inversion_core`: the inversion formula (5.3), for every contour and every bound
  `|e_z(t, 0)| ≤ B(z) E(t)` on the contour for which `B |F|` is integrable on the contour and
  `E(t) |e_{⊖s}(σ(t), 0)|` over the time scale. The paper gets such a bound from Lemma 5.1, which is
  not correct in general; `InversionTheorem.lean` has the two cases in which it holds.
-/

open Set Filter Topology MeasureTheory

open Complex (I)

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW
open BPCh3 (IsT0 HasLaplace laplaceKernel)

variable {T : TimeScale}

/-! ### Measurability of the exponential in both variables -/

instance : SFinite T.deltaMeasure := by
  have : Countable T.rightScatteredSet := T.countable_rightScatteredSet.to_subtype
  unfold TimeScale.deltaMeasure
  infer_instance

theorem measurable_cylinder : Measurable fun p : ℝ × ℂ ↦ TimeScale.cylinder p.1 p.2 := by
  unfold TimeScale.cylinder
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_snd ?_
  exact (Complex.measurable_log.comp (by fun_prop)).div (by fun_prop)

/-- `(z, t) ↦ e_z(t, 0)` is measurable for `t ≥ 0`. -/
theorem exists_measurable_deltaExp (T : TimeScale) : ∃ e : ℂ × ℝ → ℂ, Measurable e ∧
    ∀ z t, 0 ≤ t → T.deltaExp (fun _ ↦ z) t 0 = e (z, t) := by
  set M : ℝ → ℝ := (T : Set ℝ).indicator T.μ
  have hM : Measurable M := T.isRdContinuous_mu.measurable_indicator
  let g : (ℂ × ℝ) → ℝ → ℂ := fun p s ↦
    {q : (ℂ × ℝ) × ℝ | 0 ≤ q.2 ∧ q.2 < q.1.2}.indicator
      (fun q ↦ TimeScale.cylinder (M q.2) q.1.1) (p, s)
  have hg : StronglyMeasurable (Function.uncurry g) := by
    refine Measurable.stronglyMeasurable ?_
    refine (measurable_cylinder.comp (by fun_prop :
      Measurable fun q : (ℂ × ℝ) × ℝ ↦ (M q.2, q.1.1))).indicator ?_
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (by fun_prop))
  refine ⟨fun p ↦ Complex.exp (∫ s, g p s ∂T.deltaMeasure),
    Complex.measurable_exp.comp hg.integral_prod_right.measurable, fun z t ht ↦ ?_⟩
  rw [TimeScale.deltaExp, T.deltaIntegral_of_le _ ht, ← integral_indicator measurableSet_Ico]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [T.ae_mem_deltaMeasure] with s hs
  by_cases h : s ∈ Ico 0 t
  · have h' : ((z, t), s) ∈ {q : (ℂ × ℝ) × ℝ | 0 ≤ q.2 ∧ q.2 < q.1.2} := h
    simp only [g, indicator_of_mem h, indicator_of_mem h', M, indicator_of_mem hs]
  · have h' : ((z, t), s) ∉ {q : (ℂ × ℝ) × ℝ | 0 ≤ q.2 ∧ q.2 < q.1.2} := h
    simp only [g, indicator_of_notMem h, indicator_of_notMem h']

/-! ### The inner integral -/

theorem tendsto_deltaIntegral (hT : Forward T) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ici 0) T.deltaMeasure) :
    Tendsto (fun b ↦ T.deltaIntegral g 0 b) (atTopT T) (𝓝 (∫ t in Ici 0, g t ∂T.deltaMeasure)) := by
  have : (atTopT T).NeBot := (unboundedAbove hT).neBot_atTopT
  have : (atTopT T).IsCountablyGenerated := by unfold atTopT; infer_instance
  have hcov : AECover (T.deltaMeasure.restrict (Ici 0)) (atTopT T) fun b ↦ Ico 0 b :=
    ⟨by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      filter_upwards [eventually_gt_atTopT T t] with b hb using ⟨ht, hb⟩,
      fun _ ↦ measurableSet_Ico⟩
  refine (hcov.integral_tendsto_of_countably_generated hg).congr' ?_
  filter_upwards [eventually_ge_atTopT T 0] with b hb
  rw [T.deltaIntegral_of_le _ hb, Measure.restrict_restrict_of_subset Ico_subset_Ici_self]

theorem deltaIntegral_exp_exp (h0 : (0 : ℝ) ∈ T) {w z : ℂ} (hw : T.IsRegressive (fun _ ↦ w))
    (hz : T.IsRegressive (fun _ ↦ z)) (hne : w - z ≠ 0) {b : ℝ} (hb : b ∈ T) :
    T.deltaIntegral (fun t ↦ T.deltaExp (fun _ ↦ w) t 0 * laplaceKernel T z t) 0 b =
      1 / (w - z) * (T.deltaExp (fun _ ↦ w) b 0 / T.deltaExp (fun _ ↦ z) b 0) - 1 / (w - z) := by
  rw [T.deltaIntegral_eq_sub_of_hasDeltaDerivAt
    ((BPCh3.isRdContinuous_deltaExp hw h0).mul (BPCh3.isRdContinuous_laplaceKernel h0 hz))
    (fun t ht ↦ BPCh3.hasDeltaDerivAt_deltaExp_circleSub h0 hw hz hne ht.1) h0 hb,
    T.deltaExp_self, mul_one, T.deltaExp_circleSub hw hz hb h0]

/-- `∫₀^∞ e_z(t, 0) e_{⊖s}(σ(t), 0) Δt = 1/(s - z)`. -/
theorem integral_exp_kernel (hT : Forward T) {s z : ℂ} (hs : T.IsRegressive (fun _ ↦ s))
    (hz : T.IsRegressive (fun _ ↦ z)) (hne : z ≠ s)
    (hint : IntegrableOn (fun t ↦ T.deltaExp (fun _ ↦ z) t 0 * laplaceKernel T s t) (Ici 0)
      T.deltaMeasure)
    (hlim : Tendsto (fun t ↦ T.deltaExp (fun _ ↦ z) t 0 / T.deltaExp (fun _ ↦ s) t 0) (atTopT T)
      (𝓝 0)) :
    ∫ t in Ici 0, T.deltaExp (fun _ ↦ z) t 0 * laplaceKernel T s t ∂T.deltaMeasure =
      1 / (s - z) := by
  have : (atTopT T).NeBot := (unboundedAbove hT).neBot_atTopT
  have h1 := (hlim.const_mul (1 / (z - s))).sub_const (1 / (z - s))
  have h2 : (1 : ℂ) / (z - s) * 0 - 1 / (z - s) = 1 / (s - z) := by
    rw [mul_zero, zero_sub, ← neg_sub s z, div_neg, neg_neg]
  rw [h2] at h1
  refine tendsto_nhds_unique (tendsto_deltaIntegral hT hint) (h1.congr' ?_)
  filter_upwards [PSW.eventually_mem_atTopT T] with b hb
  exact (deltaIntegral_exp_exp hT.zero_mem hz hs (sub_ne_zero.2 hne) hb).symm

/-- Non-real numbers are regressive. -/
theorem isRegressive_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : T.IsRegressive (fun _ ↦ z) := by
  rw [isRegressive_const_iff]
  intro t _ h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  rw [Complex.real_smul] at h1 h2
  simp at h1 h2
  rcases h1 with h1 | h1
  · rw [h1] at h2; simp at h2
  · exact hz h1

/-! ### The Bromwich integral -/

/-- **The Bromwich integral (5.2)** over the contour given by `Y`. -/
noncomputable def bromwich (T : TimeScale) (Y : ℝ → ℝ) (F : ℂ → ℂ) (t : ℝ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∫ x, curveFun Y (fun z ↦ T.deltaExp (fun _ ↦ z) t 0 * F z) x

/-- The projection of the contour to the real axis. -/
def supp (Y : ℝ → ℝ) : Set ℝ := {x | ¬Y =ᶠ[𝓝 x] fun _ ↦ 0}

theorem isClosed_supp (Y : ℝ → ℝ) : IsClosed (supp Y) := by
  have : supp Y = {x | Y =ᶠ[𝓝 x] fun _ ↦ 0}ᶜ := rfl
  rw [this, isClosed_compl_iff]
  exact isOpen_iff_mem_nhds.2 fun x hx ↦ eventually_eventually_nhds.2 hx

variable {Y : ℝ → ℝ} {F : ℂ → ℂ} {s : ℂ}

theorem integral_curveFun_supp (Y : ℝ → ℝ) (h : ℂ → ℂ) :
    ∫ x in supp Y, curveFun Y h x = ∫ x, curveFun Y h x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  exact curveFun_eq_zero (not_not.1 hx) h

/-- `|F| |dz|` on both parts of the contour. -/
noncomputable def curveNorm (Y : ℝ → ℝ) (F : ℂ → ℂ) (x : ℝ) : ℝ :=
  (‖F (x + (-Y x : ℝ) * I)‖ + ‖F (x + Y x * I)‖) * (1 + |deriv Y x|)

theorem norm_curveFun_le {h : ℂ → ℂ} {x C : ℝ} (h1 : ‖h (x + (-Y x : ℝ) * I)‖ ≤ C)
    (h2 : ‖h (x + Y x * I)‖ ≤ C) :
    ‖curveFun Y (fun z ↦ h z * F z) x‖ ≤ C * curveNorm Y F x := by
  have e : ∀ r : ℝ, ‖(1 + r * I : ℂ)‖ ≤ 1 + |r| := fun r ↦ by
    refine (norm_add_le _ _).trans ?_
    simp
  rw [curveFun, curveNorm]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have e1 := e (-deriv Y x)
  have e2 := e (deriv Y x)
  rw [abs_neg] at e1
  have hC : 0 ≤ C := (norm_nonneg _).trans h1
  calc _ ≤ C * ‖F (x + (-Y x : ℝ) * I)‖ * (1 + |deriv Y x|) +
        C * ‖F (x + Y x * I)‖ * (1 + |deriv Y x|) := by gcongr
    _ = _ := by ring

theorem curveFun_mul (Y : ℝ → ℝ) (h : ℂ → ℂ) (k : ℂ) (x : ℝ) :
    curveFun Y h x * k = curveFun Y (fun z ↦ h z * k) x := by
  simp only [curveFun]; ring

/-- The integrand of the double integral is measurable. -/
theorem aestronglyMeasurable_double (hY : IsContour Y) (hF : Outside Y F) (D : Set ℝ) {k : ℝ → ℂ}
    (hk : AEStronglyMeasurable k (T.deltaMeasure.restrict (Ici 0))) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      curveFun Y (fun z ↦ T.deltaExp (fun _ ↦ z) p.2 0 * F z) p.1 * k p.2)
      ((volume.restrict D).prod (T.deltaMeasure.restrict (Ici 0))) := by
  obtain ⟨e, he, he'⟩ := exists_measurable_deltaExp T
  have hYc := hY.continuous
  have hcont : ∀ W : ℝ → ℝ, Continuous W → (∀ x, |W x| = Y x) →
      Measurable fun x : ℝ ↦ F (x + W x * I) := fun W hW hWY ↦
    (continuous_iff_continuousAt.2 fun x ↦ ContinuousAt.comp_of_eq
      (hF x (W x) (hWY x).ge).continuousAt
      (by fun_prop : ContinuousAt (fun x : ℝ ↦ (x + W x * I : ℂ)) x) rfl).measurable
  have m1 := hcont (fun x ↦ -Y x) hYc.neg fun x ↦ by rw [abs_neg, abs_of_nonneg (hY.nonneg x)]
  have m2 := hcont Y hYc fun x ↦ abs_of_nonneg (hY.nonneg x)
  have hd : Measurable (deriv Y) := measurable_deriv Y
  have hYm := hYc.measurable
  have key : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (e ((p.1 + (-Y p.1 : ℝ) * I : ℂ), p.2) * F (p.1 + (-Y p.1 : ℝ) * I)) *
        (1 + (-deriv Y p.1 : ℝ) * I) -
      (e ((p.1 + Y p.1 * I : ℂ), p.2) * F (p.1 + Y p.1 * I)) * (1 + deriv Y p.1 * I))
      ((volume.restrict D).prod (T.deltaMeasure.restrict (Ici 0))) := by
    refine Measurable.aestronglyMeasurable (Measurable.sub ?_ ?_)
    · exact ((he.comp (by fun_prop)).mul (m1.comp measurable_fst)).mul (by fun_prop)
    · exact ((he.comp (by fun_prop)).mul (m2.comp measurable_fst)).mul (by fun_prop)
  refine (key.mul hk.comp_snd).congr ?_
  have h0 : ∀ᵐ p ∂((volume.restrict D).prod (T.deltaMeasure.restrict (Ici 0))),
      p.2 ∈ Ici (0 : ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ici)
  filter_upwards [h0] with p hp
  simp only [curveFun, he' _ _ hp]
  rfl

/-- The inner integral at one point of the contour. -/
theorem inner_point (hT : Forward T) (hsr : T.IsRegressive (fun _ ↦ s)) {E : ℝ → ℝ}
    (hE : IntegrableOn (fun t ↦ E t * ‖laplaceKernel T s t‖) (Ici 0) T.deltaMeasure)
    (hE0 : Tendsto (fun t ↦ E t / ‖T.deltaExp (fun _ ↦ s) t 0‖) (atTopT T) (𝓝 0)) {z : ℂ} {C : ℝ}
    (hz : z.im ≠ 0) (hzs : z ≠ s)
    (hb : ∀ t ∈ T, 0 ≤ t → ‖T.deltaExp (fun _ ↦ z) t 0‖ ≤ C * E t) :
    IntegrableOn (fun t ↦ T.deltaExp (fun _ ↦ z) t 0 * laplaceKernel T s t) (Ici 0)
      T.deltaMeasure ∧
    ∫ t in Ici 0, T.deltaExp (fun _ ↦ z) t 0 * laplaceKernel T s t ∂T.deltaMeasure =
      1 / (s - z) := by
  have h0 := hT.zero_mem
  have hreg : T.IsRegressive (fun _ ↦ z) := isRegressive_of_im_ne_zero hz
  have hrd := (BPCh3.isRdContinuous_deltaExp hreg h0).mul
    (BPCh3.isRdContinuous_laplaceKernel h0 hsr)
  have hm : AEStronglyMeasurable (fun t ↦ T.deltaExp (fun _ ↦ z) t 0 * laplaceKernel T s t)
      T.deltaMeasure := (hrd.measurable_indicator.aestronglyMeasurable).congr
        (T.ae_eq_indicator_deltaMeasure _).symm
  have hint : IntegrableOn (fun t ↦ T.deltaExp (fun _ ↦ z) t 0 * laplaceKernel T s t) (Ici 0)
      T.deltaMeasure := by
    refine Integrable.mono' (Integrable.const_mul hE C) hm.restrict ?_
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure, ae_restrict_mem measurableSet_Ici]
      with t h1 h2
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb t h1 h2) (norm_nonneg _)
  refine ⟨hint, integral_exp_kernel hT hsr hreg hzs hint ?_⟩
  refine squeeze_zero_norm' (a := fun t ↦ C * (E t / ‖T.deltaExp (fun _ ↦ s) t 0‖)) ?_
    (by simpa using hE0.const_mul C)
  filter_upwards [PSW.eventually_mem_atTopT T, eventually_ge_atTopT T 0] with t ht ht0
  rw [norm_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hb t ht ht0) (norm_nonneg _)

/-- The inner integral of the integrand of the Bromwich integral. -/
theorem inner_curveFun {ν : Measure ℝ} {k : ℝ → ℂ} {e : ℂ → ℝ → ℂ} {x : ℝ} {c₁ c₂ : ℂ}
    (i1 : Integrable (fun t ↦ e (x + (-Y x : ℝ) * I) t * k t) ν)
    (i2 : Integrable (fun t ↦ e (x + Y x * I) t * k t) ν)
    (e1 : ∫ t, e (x + (-Y x : ℝ) * I) t * k t ∂ν = c₁)
    (e2 : ∫ t, e (x + Y x * I) t * k t ∂ν = c₂) :
    ∫ t, curveFun Y (fun z ↦ e z t * F z) x * k t ∂ν =
      F (x + (-Y x : ℝ) * I) * (1 + (-deriv Y x : ℝ) * I) * c₁ -
        F (x + Y x * I) * (1 + deriv Y x * I) * c₂ := by
  have h : ∀ t, curveFun Y (fun z ↦ e z t * F z) x * k t =
      (F (x + (-Y x : ℝ) * I) * (1 + (-deriv Y x : ℝ) * I)) * (e (x + (-Y x : ℝ) * I) t * k t) -
        (F (x + Y x * I) * (1 + deriv Y x * I)) * (e (x + Y x * I) t * k t) := fun t ↦ by
    simp only [curveFun]; ring
  simp only [h]
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    e1, e2]

/-- **The core of Theorem 5.2.** Suppose that `F` is holomorphic outside of the contour and on it
and tends to `0` at infinity there, that `|e_z(t, 0)| ≤ B(x) E(t)` at the points `z = x ± i Y(x)` of
the contour, that `B |F|` is integrable on the contour, and that `E(t)/|e_s(σ(t), 0)|` is
integrable over the time scale and `E(t)/|e_s(t, 0)| → 0`. Then the Laplace transform of the
Bromwich integral at `s` is `F(s)`. -/
theorem inversion_core (hT : Forward T) (hY : IsContour Y) (hF : Outside Y F)
    (hF0 : VanishesOutside Y F) (hs : StrictlyOutside Y s) (hsr : T.IsRegressive (fun _ ↦ s))
    {B E : ℝ → ℝ}
    (hBE : ∀ x ∈ supp Y, Y x ≠ 0 → ∀ t ∈ T, 0 ≤ t →
      ‖T.deltaExp (fun _ ↦ (x + (-Y x : ℝ) * I : ℂ)) t 0‖ ≤ B x * E t ∧
      ‖T.deltaExp (fun _ ↦ (x + Y x * I : ℂ)) t 0‖ ≤ B x * E t)
    (hB : IntegrableOn (fun x ↦ B x * curveNorm Y F x) (supp Y))
    (hE : IntegrableOn (fun t ↦ E t * ‖laplaceKernel T s t‖) (Ici 0) T.deltaMeasure)
    (hE0 : Tendsto (fun t ↦ E t / ‖T.deltaExp (fun _ ↦ s) t 0‖) (atTopT T) (𝓝 0)) :
    IntegrableOn (fun t ↦ bromwich T Y F t * laplaceKernel T s t) (Ici 0) T.deltaMeasure ∧
      HasLaplace T (bromwich T Y F) s (F s) := by
  have h0 := hT.zero_mem
  have hkrd := BPCh3.isRdContinuous_laplaceKernel h0 hsr
  have hkm : AEStronglyMeasurable (laplaceKernel T s) (T.deltaMeasure.restrict (Ici 0)) :=
    ((hkrd.measurable_indicator.aestronglyMeasurable).congr
      (T.ae_eq_indicator_deltaMeasure _).symm).restrict
  set G : ℝ × ℝ → ℂ := fun p ↦
    curveFun Y (fun z ↦ T.deltaExp (fun _ ↦ z) p.2 0 * F z) p.1 * laplaceKernel T s p.2
  set μ := volume.restrict (supp Y)
  set ν := T.deltaMeasure.restrict (Ici 0)
  have hDm : MeasurableSet (supp Y) := (isClosed_supp Y).measurableSet
  have hTν : ∀ᵐ t ∂ν, t ∈ T ∧ 0 ≤ t := by
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure, ae_restrict_mem measurableSet_Ici]
      with t h1 h2 using ⟨h1, h2⟩
  have c1 : ∀ᵐ x ∂μ, Y x ≠ 0 := by
    filter_upwards [ae_restrict_of_ae
      ((SqrtAnalyticAt.countable_zero hY.sqrtAnalytic).ae_notMem volume), ae_restrict_mem hDm]
      with x hx hxD h using hxD (not_not.1 hx h)
  -- absolute convergence of the double integral
  have hG : Integrable G (μ.prod ν) := by
    refine Integrable.mono' (Integrable.mul_prod hB hE)
      (aestronglyMeasurable_double hY hF _ hkm) ?_
    have a1 : ∀ᵐ p ∂(μ.prod ν), p.1 ∈ supp Y ∧ Y p.1 ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem hDm).and c1)
    have a2 : ∀ᵐ p ∂(μ.prod ν), p.2 ∈ T ∧ 0 ≤ p.2 := Measure.quasiMeasurePreserving_snd.ae hTν
    filter_upwards [a1, a2] with p hp1 hp2
    obtain ⟨b1, b2⟩ := hBE p.1 hp1.1 hp1.2 p.2 hp2.1 hp2.2
    rw [norm_mul]
    have b3 := norm_curveFun_le (F := F) (h := fun z ↦ T.deltaExp (fun _ ↦ z) p.2 0) b1 b2
    refine (mul_le_mul_of_nonneg_right b3 (norm_nonneg _)).trans (le_of_eq ?_)
    ring
  -- the inner integral over the time scale
  have hinner : ∀ᵐ x ∂μ, ∫ t, G (x, t) ∂ν = curveFun Y (fun z ↦ F z / (s - z)) x := by
    filter_upwards [c1, ae_restrict_mem hDm] with x hYx hxD
    have hxD' : ¬Y =ᶠ[𝓝 x] fun _ ↦ 0 := hxD
    have n1 : (x + (-Y x : ℝ) * I : ℂ) ≠ s := ne_of_strictlyOutside (y := -Y x) hs hxD'
      (by rw [abs_neg, abs_of_nonneg (hY.nonneg x)])
    have n2 : (x + Y x * I : ℂ) ≠ s := ne_of_strictlyOutside (y := Y x) hs hxD'
      (abs_of_nonneg (hY.nonneg x)).le
    have m1 : (x + (-Y x : ℝ) * I : ℂ).im ≠ 0 := by simpa using hYx
    have m2 : (x + Y x * I : ℂ).im ≠ 0 := by simpa using hYx
    obtain ⟨i1, e1⟩ := inner_point hT hsr hE hE0 m1 n1
      fun t ht ht0 ↦ (hBE x hxD hYx t ht ht0).1
    obtain ⟨i2, e2⟩ := inner_point hT hsr hE hE0 m2 n2
      fun t ht ht0 ↦ (hBE x hxD hYx t ht ht0).2
    refine (inner_curveFun (e := fun z t ↦ T.deltaExp (fun _ ↦ z) t 0) i1 i2 e1 e2).trans ?_
    rw [curveFun]
    ring
  -- the outer integral, by Cauchy's formula
  have hc1 : Integrable (curveFun Y fun z ↦ F z / (s - z)) := by
    have h1 : IntegrableOn (curveFun Y fun z ↦ F z / (s - z)) (supp Y) :=
      hG.integral_prod_left.congr hinner
    exact (integrableOn_iff_integrable_of_support_subset fun x hx ↦ by
      by_contra h; exact hx (curveFun_eq_zero (not_not.1 h) _)).1 h1
  have hbrom : ∀ t, bromwich T Y F t * laplaceKernel T s t =
      (2 * Real.pi * I)⁻¹ * ∫ x, G (x, t) ∂μ := fun t ↦ by
    rw [bromwich, ← integral_curveFun_supp, mul_assoc, ← integral_mul_const]
  have hint : IntegrableOn (fun t ↦ bromwich T Y F t * laplaceKernel T s t) (Ici 0)
      T.deltaMeasure := by
    simp only [hbrom]
    exact hG.integral_prod_right.const_mul _
  refine ⟨hint, hsr, ?_⟩
  have h1 := tendsto_deltaIntegral hT hint
  have h2 : ∫ t in Ici 0, bromwich T Y F t * laplaceKernel T s t ∂T.deltaMeasure = F s := by
    simp only [hbrom]
    rw [integral_const_mul, ← integral_integral_swap (f := fun x t ↦ G (x, t)) hG,
      integral_congr_ae hinner, integral_curveFun_supp, cauchy_curve hY hF hF0 hs hc1]
    have : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp
  rwa [h2] at h1

end ErgodicLaplace
