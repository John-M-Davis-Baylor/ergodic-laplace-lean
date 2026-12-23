/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Section4
import ErgodicPSW.Algorithm
import BPCh3.Laplace.Basic

/-!
# Section 2: the region of convergence and the averages (2.1)

For `f` of exponential order `c` the integrand of the Laplace transform is bounded by a multiple of
`|e_{c ⊖ z}(σ(t), 0)|`. The averages in (2.1) are the averages of the growth rate of `e_{c ⊖ z}`.

## Main definitions

* `ExpOrder T c f`: `|f(t)| ≤ M e_c(t, 0)`.
* `gap T c z t`: the average in (2.1).
* `ConvergesAbs`, `ROC`: absolute convergence of the transform (1.1), and the set of all regressive
  `z` at which it converges absolutely for every rd-continuous `f` of exponential order `c`.

## Main statements

* `convergesAbs_of_gap`: if the upper limit in (2.1) is negative, the transform converges
  absolutely. No bound on the graininess is needed.
* `not_hasLaplace_of_gap`: if the upper limit is positive, the transform of `e_c(·, 0)` diverges,
  even conditionally. So (2.1) is sharp up to the case of upper limit `0`.
-/

open Set Filter Topology MeasureTheory

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW
open BPCh3 (IsT0 HasLaplace laplaceKernel)

variable {T : TimeScale}

/-- `f` is of exponential order `c`: `|f(t)| ≤ M e_c(t, 0)` for `t ≥ 0`. -/
def ExpOrder (T : TimeScale) (c : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ M, ∀ t ∈ T, 0 ≤ t → ‖f t‖ ≤ M * ‖T.deltaExp (fun _ ↦ (c : ℂ)) t 0‖

/-- The average of (2.1): `(1/t) ∫₀ᵗ lim_{ω → μ(τ)} log |(1 + ω c)/(1 + ω z)| / ω Δτ`. -/
noncomputable def gap (T : TimeScale) (c : ℝ) (z : ℂ) (t : ℝ) : ℝ :=
  avgGrowth T c 0 t - avgGrowth T z 0 t

/-- Absolute convergence of the Laplace transform (1.1). -/
def ConvergesAbs (T : TimeScale) (f : ℝ → ℂ) (z : ℂ) : Prop :=
  IntegrableOn (fun t ↦ f t * laplaceKernel T z t) (Ici 0) T.deltaMeasure

/-- The region of convergence for functions of exponential order `c`. -/
def ROC (T : TimeScale) (c : ℝ) : Set ℂ :=
  {z | T.IsRegressive (fun _ ↦ z) ∧
    ∀ f, T.IsRdContinuous f → ExpOrder T c f → ConvergesAbs T f z}

theorem isRegressive_ofReal {c : ℝ} (hc : 0 ≤ c) : T.IsRegressive (fun _ ↦ (c : ℂ)) := by
  rw [isRegressive_const_iff]
  intro t _ h
  rw [Complex.real_smul] at h
  have h1 : (1 : ℝ) + T.μ t * c = 0 := by exact_mod_cast h
  have h2 : 0 ≤ T.μ t := T.mu_nonneg t
  nlinarith [mul_nonneg h2 hc]

/-- `|e_{c ⊖ z}(t, 0)| = exp (t · gap)`. -/
theorem norm_ratio (h0 : (0 : ℝ) ∈ T) (c : ℝ) (z : ℂ) {t : ℝ} (ht : t ∈ T) (htpos : 0 < t) :
    ‖T.deltaExp (fun _ ↦ (c : ℂ)) t 0‖ / ‖T.deltaExp (fun _ ↦ z) t 0‖ =
      Real.exp (t * gap T c z t) := by
  rw [norm_deltaExp (isRdContinuous_const T _) ht h0,
    norm_deltaExp (isRdContinuous_const T _) ht h0,
    ← Real.exp_sub]
  congr 1
  unfold gap avgGrowth
  rw [sub_zero]
  field_simp

/-- The kernel is `1 / e_z(σ(t), 0)`. -/
theorem laplaceKernel_eq (h0 : (0 : ℝ) ∈ T) {z : ℂ} (hz : T.IsRegressive (fun _ ↦ z)) {t : ℝ}
    (ht : t ∈ T) : laplaceKernel T z t = (T.deltaExp (fun _ ↦ z) (T.σ t) 0)⁻¹ :=
  T.deltaExp_circleMinus hz (T.sigma_mem ht) h0

/-- `e_c(·, 0)` is nondecreasing for `c ≥ 0`. -/
theorem norm_deltaExp_le_sigma (h0 : (0 : ℝ) ∈ T) {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : t ∈ T) :
    ‖T.deltaExp (fun _ ↦ (c : ℂ)) t 0‖ ≤ ‖T.deltaExp (fun _ ↦ (c : ℂ)) (T.σ t) 0‖ := by
  rw [T.deltaExp_sigma (isRegressive_ofReal hc) ht h0, norm_mul]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  have h1 : (1 : ℂ) + T.μ t • (c : ℂ) = ((1 + T.μ t * c : ℝ) : ℂ) := by
    rw [Complex.real_smul]; push_cast; ring
  have h2 := mul_nonneg (T.mu_nonneg t) hc
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

/-- The integrand is dominated by `|e_{c ⊖ z}(σ(t), 0)|`. -/
theorem norm_integrand_le (h0 : (0 : ℝ) ∈ T) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hz : T.IsRegressive (fun _ ↦ z)) {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : t ∈ T)
    (hf : ‖f t‖ ≤ M * ‖T.deltaExp (fun _ ↦ (c : ℂ)) t 0‖) :
    ‖f t * laplaceKernel T z t‖ ≤ M * (‖T.deltaExp (fun _ ↦ (c : ℂ)) (T.σ t) 0‖ /
      ‖T.deltaExp (fun _ ↦ z) (T.σ t) 0‖) := by
  rw [norm_mul, laplaceKernel_eq h0 hz ht, norm_inv, div_eq_mul_inv, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (hf.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (norm_deltaExp_le_sigma h0 hc ht) hM

/-- `0 ∈ T` and `T` is unbounded above. The transform over `[0, ∞)` only needs this, so that the
results of this section also apply to the forward part of a bilateral transform. -/
structure Forward (T : TimeScale) : Prop where
  zero_mem : (0 : ℝ) ∈ T
  not_bddAbove : ¬BddAbove (T : Set ℝ)

theorem forward (hT : IsT0 T) : Forward T := ⟨hT.zero_mem, hT.not_bddAbove⟩

theorem unboundedAbove (hT : Forward T) : UnboundedAbove T := fun r ↦ by
  obtain ⟨t, ht, h⟩ := not_bddAbove_iff.1 hT.not_bddAbove r
  exact ⟨t, ht, h⟩

/-- An rd-continuous function with bounded integrals of its norm is integrable on `[0, ∞)`. -/
theorem integrableOn_of_bounded (hT : Forward T) {g : ℝ → ℂ} (hg : T.IsRdContinuous g) {I : ℝ}
    (hI : ∀ b ∈ T, 0 ≤ b → ∫ t in Ico 0 b, ‖g t‖ ∂T.deltaMeasure ≤ I) :
    IntegrableOn g (Ici 0) T.deltaMeasure := by
  choose b hb hbn using fun n : ℕ ↦ unboundedAbove hT n
  have hb' : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hbn n).le) tendsto_natCast_atTop_atTop
  have hr : ∀ n, (T.deltaMeasure.restrict (Ici 0)).restrict (Ico 0 (b n)) =
      T.deltaMeasure.restrict (Ico 0 (b n)) := fun n ↦
    Measure.restrict_restrict_of_subset Ico_subset_Ici_self
  have hcov : AECover (T.deltaMeasure.restrict (Ici 0)) atTop fun n ↦ Ico 0 (b n) :=
    ⟨by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      filter_upwards [hb'.eventually_gt_atTop t] with n hn using ⟨ht, hn⟩,
      fun _ ↦ measurableSet_Ico⟩
  refine hcov.integrable_of_integral_norm_bounded I (fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · rw [IntegrableOn, hr]; exact hg.integrableOn_Ico hT.zero_mem (hb n)
  · rw [hr]; exact hI _ (hb n) (n.cast_nonneg.trans (hbn n).le)

/-- For `α > 0` the kernel `e_{⊖α}(σ(t), 0)` is integrable: its integrals are at most `1/α`. -/
theorem integrableOn_kernel (hT : Forward T) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (laplaceKernel T α) (Ici 0) T.deltaMeasure := by
  have h0 := hT.zero_mem
  have hr := isRegressive_ofReal (T := T) hα.le
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hrd := BPCh3.isRdContinuous_laplaceKernel h0 hr
  refine integrableOn_of_bounded hT hrd (I := 1 / α) fun b hb hb0 ↦ ?_
  have hpos : T.IsPosRegressive fun _ ↦ α := ⟨isRdContinuous_const T _, fun t _ ↦ by
    have := mul_nonneg (T.mu_nonneg t) hα.le
    linarith⟩
  have hreg : T.IsRegressive fun _ : ℝ ↦ α := hpos.isRegressive
  have hE : ∀ t ∈ T, T.deltaExp (fun _ ↦ (α : ℂ)) t 0 = (T.deltaExpReal (fun _ ↦ α) t 0 : ℝ) :=
    fun t ht ↦ (T.ofReal_deltaExpReal hreg ht h0).symm
  have hEpos : ∀ t ∈ T, 0 < T.deltaExpReal (fun _ ↦ α) t 0 := fun t ht ↦
    T.deltaExpReal_pos hpos ht h0
  have hK : ∀ t ∈ T, laplaceKernel T α t = (‖laplaceKernel T α t‖ : ℝ) := fun t ht ↦ by
    have h := hEpos _ (T.sigma_mem ht)
    rw [laplaceKernel_eq h0 hr ht, hE _ (T.sigma_mem ht), norm_inv, Complex.norm_real,
      Real.norm_of_nonneg h.le]
    push_cast; rfl
  have hF : ∀ t ∈ T.kappa, T.HasDeltaDerivAt
      (fun s ↦ -(1 / (α : ℂ)) * T.deltaExp (T.circleMinus (fun _ ↦ (α : ℂ))) s 0)
      (laplaceKernel T α t) t := fun t ht ↦ by
    convert (T.hasDeltaDerivAt_deltaExp hr.circleMinus h0 ht.1).const_mul (-(1 / (α : ℂ))) using 1
    rw [(BPCh3.deltaExp_circleMinus_sigma hr h0 ht.1).2 hα']
    field_simp
  have h1 := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrd hF h0 hb
  rw [T.deltaIntegral_of_le _ hb0, T.deltaExp_self, T.deltaExp_circleMinus hr hb h0, hE b hb] at h1
  have h2 : ∫ t in Ico 0 b, laplaceKernel T α t ∂T.deltaMeasure =
      ((∫ t in Ico 0 b, ‖laplaceKernel T α t‖ ∂T.deltaMeasure : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure] with t ht using hK t ht
  rw [h2] at h1
  have h3 : ∫ t in Ico 0 b, ‖laplaceKernel T α t‖ ∂T.deltaMeasure =
      1 / α - 1 / α * (T.deltaExpReal (fun _ ↦ α) b 0)⁻¹ := by
    apply Complex.ofReal_injective
    rw [h1]; push_cast; ring
  rw [h3]
  have := hEpos b hb
  have : 0 ≤ 1 / α * (T.deltaExpReal (fun _ ↦ α) b 0)⁻¹ := by positivity
  linarith

/-- `e_α(t, 0) ≤ exp (α t)`. -/
theorem norm_deltaExp_le_exp (h0 : (0 : ℝ) ∈ T) {α : ℝ} (hα : 0 ≤ α) {t : ℝ} (ht : t ∈ T)
    (h0t : 0 ≤ t) : ‖T.deltaExp (fun _ ↦ (α : ℂ)) t 0‖ ≤ Real.exp (α * t) := by
  rw [norm_deltaExp (isRdContinuous_const T _) ht h0]
  refine Real.exp_le_exp.2 ?_
  have h1 := T.deltaIntegral_mono (f := hilgerRealPart T fun _ ↦ (α : ℂ)) (g := fun _ ↦ α)
    (isRdContinuous_hilgerRealPart (isRdContinuous_const T _)) (isRdContinuous_const T _) h0 ht h0t
    fun u _ ↦ ?_
  · rw [T.deltaIntegral_const h0 ht, sub_zero, smul_eq_mul, mul_comm] at h1; exact h1
  · have hμ := T.mu_nonneg u
    unfold hilgerRealPart
    rcases hμ.eq_or_lt with h | h
    · rw [← h, logRate_zero, Complex.ofReal_re]
    · have hp := mul_nonneg hμ hα
      have h2 : (1 : ℂ) + (T.μ u : ℂ) * α = ((1 + T.μ u * α : ℝ) : ℂ) := by push_cast; ring
      rw [logRate_of_ne_zero h.ne', h2, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        div_le_iff₀ h]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + T.μ u * α by linarith)]

/-- **Section 2, sufficiency of (2.1).** If the upper limit of the averages is negative, the
Laplace transform of every function of exponential order `c` converges absolutely at `z`. -/
theorem convergesAbs_of_gap (hT : Forward T) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hz : T.IsRegressive (fun _ ↦ z)) (hgap : ∃ α > 0, ∀ᶠ t in atTopT T, gap T c z t ≤ -α)
    {f : ℝ → ℂ} (hf : T.IsRdContinuous f) (hfo : ExpOrder T c f) : ConvergesAbs T f z := by
  have h0 := hT.zero_mem
  obtain ⟨α, hα, hgap⟩ := hgap
  obtain ⟨R, hR⟩ := eventually_atTopT_iff.1 hgap
  obtain ⟨M, hM⟩ := hfo
  obtain ⟨b, hb, hRb⟩ := unboundedAbove hT (max R 0)
  have hbR := (le_max_left R 0).trans hRb.le
  have hb0 := (le_max_right R 0).trans_lt hRb
  have hrd := hf.mul (BPCh3.isRdContinuous_laplaceKernel h0 hz)
  have hfm : AEStronglyMeasurable (fun t ↦ f t * laplaceKernel T z t) T.deltaMeasure :=
    (hrd.measurable_indicator.aestronglyMeasurable).congr
      (T.ae_eq_indicator_deltaMeasure _).symm
  unfold ConvergesAbs
  rw [← Ico_union_Ici_eq_Ici hb0.le]
  refine (hrd.integrableOn_Ico h0 hb).union ?_
  refine Integrable.mono' (g := fun t ↦ |M| * ‖laplaceKernel T α t‖)
    (((integrableOn_kernel hT hα).mono_set (Ici_subset_Ici.2 hb0.le)).norm.const_mul _)
    hfm.restrict ?_
  filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure, ae_restrict_mem measurableSet_Ici]
    with t ht hbt
  have hbt : b ≤ t := hbt
  have hσ := T.le_sigma t
  have ht0 : 0 ≤ t := hb0.le.trans hbt
  refine (norm_integrand_le h0 hc hz (abs_nonneg M) ht ((hM t ht ht0).trans
    (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg M)
  have hσ0 : 0 < T.σ t := by linarith
  rw [norm_ratio h0 c z (T.sigma_mem ht) hσ0, laplaceKernel_eq h0 (isRegressive_ofReal hα.le) ht,
    norm_inv]
  have h1 := norm_deltaExp_le_exp h0 hα.le (T.sigma_mem ht) hσ0.le
  have h2 : 0 < ‖T.deltaExp (fun _ ↦ (α : ℂ)) (T.σ t) 0‖ :=
    norm_pos_iff.2 (T.deltaExp_ne_zero _ _ _)
  refine le_trans ?_ (inv_anti₀ h2 h1)
  rw [← Real.exp_neg]
  refine Real.exp_le_exp.2 ?_
  have := hR _ (T.sigma_mem ht) (by linarith)
  nlinarith

/-- The partial integrals for `f = e_c(·, 0)`. -/
theorem deltaIntegral_exp_kernel (h0 : (0 : ℝ) ∈ T) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hz : T.IsRegressive (fun _ ↦ z)) (hne : (c : ℂ) - z ≠ 0) {b : ℝ} (hb : b ∈ T) :
    T.deltaIntegral (fun t ↦ T.deltaExp (fun _ ↦ (c : ℂ)) t 0 * laplaceKernel T z t) 0 b =
      1 / (c - z) * (T.deltaExp (fun _ ↦ (c : ℂ)) b 0 / T.deltaExp (fun _ ↦ z) b 0) -
        1 / (c - z) := by
  have hcr := isRegressive_ofReal (T := T) hc
  rw [T.deltaIntegral_eq_sub_of_hasDeltaDerivAt
    ((BPCh3.isRdContinuous_deltaExp hcr h0).mul (BPCh3.isRdContinuous_laplaceKernel h0 hz))
    (fun t ht ↦ BPCh3.hasDeltaDerivAt_deltaExp_circleSub h0 hcr hz hne ht.1) h0 hb,
    T.deltaExp_self, mul_one, T.deltaExp_circleSub hcr hz hb h0]

/-- If the upper limit in (2.1) is positive, the partial integrals for `e_c(·, 0)` are unbounded. -/
theorem frequently_large (hT : Forward T) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hz : T.IsRegressive (fun _ ↦ z)) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∃ᶠ t in atTopT T, ε ≤ gap T c z t) (C : ℝ) :
    ∃ᶠ b in atTopT T, C <
      ‖T.deltaIntegral (fun t ↦ T.deltaExp (fun _ ↦ (c : ℂ)) t 0 * laplaceKernel T z t) 0 b‖ := by
  have h0 := hT.zero_mem
  have hne : (c : ℂ) - z ≠ 0 := by
    intro h
    obtain ⟨t, ht⟩ := hgap.exists
    rw [← sub_eq_zero.1 h] at ht
    simp only [gap, sub_self] at ht
    linarith
  set N := ‖(1 : ℂ) / (c - z)‖
  have hN : 0 < N := norm_pos_iff.2 (one_div_ne_zero hne)
  have hlim : ∀ᶠ t in atTopT T, (C + N) / N < Real.exp (t * ε) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (t * ε)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hε)
    exact (h1.eventually_gt_atTop _).filter_mono inf_le_left
  refine (hgap.and_eventually (hlim.and ((PSW.eventually_mem_atTopT T).and
    (eventually_gt_atTopT T 0)))).mono fun b ⟨h1, h2, hb, hb0⟩ ↦ ?_
  rw [deltaIntegral_exp_kernel h0 hc hz hne hb]
  refine lt_of_lt_of_le ?_ (norm_sub_norm_le _ _)
  rw [norm_mul, norm_div (T.deltaExp _ _ _), norm_ratio h0 c z hb hb0]
  have h3 : Real.exp (b * ε) ≤ Real.exp (b * gap T c z b) := Real.exp_le_exp.2 (by gcongr)
  have h4 := (div_lt_iff₀ hN).1 (h2.trans_le h3)
  change C < N * _ - N
  linarith

/-- **Section 2, sharpness of (2.1).** If the upper limit is positive, the Laplace transform of
`e_c(·, 0)` does not exist at `z`, not even as an improper integral. -/
theorem not_hasLaplace_of_gap (hT : Forward T) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hz : T.IsRegressive (fun _ ↦ z)) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∃ᶠ t in atTopT T, ε ≤ gap T c z t) (X : ℂ) :
    ¬HasLaplace T (fun t ↦ T.deltaExp (fun _ ↦ (c : ℂ)) t 0) z X := by
  rintro ⟨-, h⟩
  obtain ⟨b, h1, h2⟩ := ((frequently_large hT hc hz hε hgap (‖X‖ + 1)).and_eventually
    (h.norm.eventually_lt_const (lt_add_one ‖X‖))).exists
  exact absurd h1 h2.not_gt

theorem expOrder_self (T : TimeScale) (c : ℝ) :
    ExpOrder T c fun t ↦ T.deltaExp (fun _ ↦ (c : ℂ)) t 0 := ⟨1, fun t _ _ ↦ by rw [one_mul]⟩

/-- **Section 2, the region of convergence**, lower bound. -/
theorem mem_ROC_of_gap (hT : Forward T) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hz : T.IsRegressive (fun _ ↦ z)) (hgap : ∃ α > 0, ∀ᶠ t in atTopT T, gap T c z t ≤ -α) :
    z ∈ ROC T c :=
  ⟨hz, fun _ hf hfo ↦ convergesAbs_of_gap hT hc hz hgap hf hfo⟩

/-- **Section 2, the region of convergence**, upper bound: at every point of the region of
convergence the upper limit in (2.1) is at most `0`. -/
theorem gap_le_of_mem_ROC (hT : Forward T) {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (h : z ∈ ROC T c) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ t in atTopT T, gap T c z t ≤ ε := by
  by_contra hcon
  have h0 := hT.zero_mem
  have h1 : ∃ᶠ t in atTopT T, ε ≤ gap T c z t :=
    (not_eventually.1 hcon).mono fun t ht ↦ (not_le.1 ht).le
  have h2 := h.2 _ (BPCh3.isRdContinuous_deltaExp (isRegressive_ofReal hc) h0) (expOrder_self T c)
  obtain ⟨b, h3, hb⟩ := ((frequently_large hT hc h.1 hε h1
    (∫ t in Ici 0, ‖T.deltaExp (fun _ ↦ (c : ℂ)) t 0 * laplaceKernel T z t‖
      ∂T.deltaMeasure)).and_eventually
      (eventually_gt_atTopT T 0)).exists
  refine absurd h3 (not_lt.2 ?_)
  rw [T.deltaIntegral_of_le _ hb.le]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set (Integrable.norm h2) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ hx ↦ hx.1))

end ErgodicLaplace
