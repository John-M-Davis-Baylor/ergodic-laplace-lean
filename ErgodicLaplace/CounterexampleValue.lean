/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Inversion
import ErgodicLaplace.Periodic

/-!
# Section 5: a time scale with two jumps at the beginning

`TJ = {0, 1} ∪ [2, 3] ∪ {4} ∪ [5, 6] ∪ {7} ∪ …` is periodic with extended graininesses
`1, 1, 1*, 1, 1, 1*, …`. We prove that every rd-continuous function `f` of exponential order with
`L{f}(s) = 1/s²` for all large real `s` satisfies `f(1) = 1`.

## Main statements

* `eq_one_of_hasLaplace`: this statement.
-/

open Set Filter Topology MeasureTheory

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW
open BPCh3 (IsT0 HasLaplace laplaceKernel)

/-- The extended graininesses `1, 1, 1*, 1, 1, 1*, …`. -/
noncomputable def TJ : GrainSeq where
  s _ := 1
  star n := decide (n % 3 = 2)
  pos _ := one_pos
  tendsto := tendsto_sum_of_le one_pos fun _ ↦ le_rfl
  maximal n h := by simp at h ⊢; omega

/-- The labels `0` for a jump and `1` for an interval. -/
def labelJ (n : ℕ) : Fin 2 := if n % 3 = 2 then 1 else 0

/-- The extended graininesses of `TJ`. -/
def grainJ : Fin 2 → ℝ × Bool := ![(1, false), (1, true)]

/-- Two jumps and one interval in each period. -/
def countJ : Fin 2 → ℕ := ![2, 1]

theorem grainJ_pos (k : Fin 2) : 0 < (grainJ k).1 := by fin_cases k <;> simp [grainJ]
theorem countJ_pos (k : Fin 2) : 0 < countJ k := by fin_cases k <;> simp [countJ]
theorem countJ_pos' (k : Fin 2) : (0 : ℝ) < countJ k := by exact_mod_cast countJ_pos k

theorem TJ_labels (n : ℕ) : TJ.D.g n = grainJ (labelJ n) := by
  rw [GrainSeq.D_g]; by_cases h : n % 3 = 2 <;> simp [TJ, labelJ, grainJ, h]

theorem labelJ_cnt (k : Fin 2) : cnt labelJ 3 k = countJ k := by fin_cases k <;> rfl

theorem TJ_region {c : ℝ} (hc : 0 ≤ c) :
    convRegion TJ.T c = component grainJ (fun k ↦ (countJ k : ℝ)) c :=
  periodic_region (isT0_grainSeq _) TJ.D (grainSeq_zero _) TJ_labels grainJ_pos three_pos
    (fun i ↦ by simp [labelJ]) labelJ_cnt countJ_pos hc

theorem growthJ (z : ℂ) : growth grainJ (fun k ↦ (countJ k : ℝ)) z =
    Real.exp z.re * ‖1 + z‖ ^ 2 := by
  rw [growth, Finset.sum_filter, Finset.prod_filter, Fin.sum_univ_two, Fin.prod_univ_two]
  simp [grainJ, countJ]

/-! ### The first points of the time scale -/

theorem TJ_pt (n : ℕ) : TJ.D.t n = n := by
  change TJ.pt n = n
  simp [GrainSeq.pt, TJ]

theorem TJ_mem (n : ℕ) : (n : ℝ) ∈ TJ.T := TJ_pt n ▸ TJ.D.mem n

theorem TJ_sigma0 : TJ.T.σ 0 = 1 := by
  have := TJ.D.jump 0 (by rfl); simpa [TJ_pt] using this

theorem TJ_sigma1 : TJ.T.σ 1 = 2 := by
  have := TJ.D.jump 1 (by rfl)
  rw [TJ_pt, TJ_pt] at this
  norm_num at this; exact this

theorem TJ_mu0 : TJ.T.μ 0 = 1 := by simp [TimeScale.μ, TJ_sigma0]
theorem TJ_mu1 : TJ.T.μ 1 = 1 := by rw [TimeScale.μ, TJ_sigma1]; norm_num

theorem mem0 : (0 : ℝ) ∈ TJ.T := by simpa using TJ_mem 0
theorem mem1 : (1 : ℝ) ∈ TJ.T := by simpa using TJ_mem 1
theorem mem2 : (2 : ℝ) ∈ TJ.T := by simpa using TJ_mem 2
theorem mem3 : (3 : ℝ) ∈ TJ.T := by simpa using TJ_mem 3

theorem TJ_star2 : TJ.D.star 2 = true := by rfl

/-- `e_z(1, 0) = 1 + z`. -/
theorem TJ_exp1 {z : ℂ} (hz : TJ.T.IsRegressive (fun _ ↦ z)) :
    TJ.T.deltaExp (fun _ ↦ z) 1 0 = 1 + z := by
  have := TJ.T.deltaExp_sigma hz mem0 mem0
  rw [TJ_sigma0, TJ_mu0, one_smul, TimeScale.deltaExp_self, mul_one] at this
  exact this

theorem TJ_exp2 {z : ℂ} (hz : TJ.T.IsRegressive (fun _ ↦ z)) :
    TJ.T.deltaExp (fun _ ↦ z) 2 0 = (1 + z) ^ 2 := by
  have := TJ.T.deltaExp_sigma hz mem1 mem0
  rw [TJ_sigma1, TJ_mu1, one_smul, TJ_exp1 hz] at this
  rw [this]; ring

/-! ### The kernel for large `s` -/

/-- The growth rate of `e_s`. -/
noncomputable def rate (s : ℝ) : ℝ → ℝ := hilgerRealPart TJ.T fun _ ↦ (s : ℂ)

theorem rate_rd (s : ℝ) : TJ.T.IsRdContinuous (rate s) :=
  isRdContinuous_hilgerRealPart (isRdContinuous_const _ _)

theorem rate_mono {s₀ s : ℝ} (h0 : 0 ≤ s₀) (h : s₀ ≤ s) (t : ℝ) : rate s₀ t ≤ rate s t := by
  have hμ := TJ.T.mu_nonneg t
  unfold rate hilgerRealPart
  rcases hμ.eq_or_lt with h1 | h1
  · simpa [← h1] using h
  · rw [logRate_of_ne_zero h1.ne', logRate_of_ne_zero h1.ne']
    refine div_le_div_of_nonneg_right ?_ hμ
    have e : ∀ a : ℝ, 0 ≤ a → ‖1 + (TJ.T.μ t : ℂ) * (a : ℂ)‖ = 1 + TJ.T.μ t * a := fun a ha ↦ by
      have h2 : (1 : ℂ) + (TJ.T.μ t : ℂ) * (a : ℂ) = ((1 + TJ.T.μ t * a : ℝ) : ℂ) := by
        push_cast; ring
      rw [h2, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e _ h0, e _ (h0.trans h)]
    exact Real.log_le_log (by positivity) (by gcongr)

theorem rate_zero (t : ℝ) : rate 0 t = 0 := by
  unfold rate hilgerRealPart logRate; simp

/-- For `t ≥ 2`, `(1 + s)² |e_{⊖s}(σ(t), 0)| = exp (-∫₂^σ(t) rate)`. -/
theorem norm_kernelJ {s : ℝ} (hs : 0 ≤ s) {t : ℝ} (ht : t ∈ TJ.T) :
    ‖((1 + s) ^ 2 : ℂ) * laplaceKernel TJ.T s t‖ =
      Real.exp (-TJ.T.deltaIntegral (rate s) 2 (TJ.T.σ t)) := by
  have hreg := isRegressive_ofReal (T := TJ.T) hs
  have hσ := TJ.T.sigma_mem ht
  rw [laplaceKernel_eq mem0 hreg ht, norm_mul, ← TJ_exp2 hreg, norm_inv,
    norm_deltaExp (isRdContinuous_const _ _) mem2 mem0,
    norm_deltaExp (isRdContinuous_const _ _) hσ mem0, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  have := TJ.T.deltaIntegral_add_adjacent (rate_rd s) mem0 mem2 hσ
  unfold rate at this ⊢
  linarith

theorem norm_kernelJ_anti {s₀ s : ℝ} (h0 : 0 ≤ s₀) (h : s₀ ≤ s) {t : ℝ} (ht : t ∈ TJ.T)
    (h2 : 2 ≤ t) : ‖((1 + s) ^ 2 : ℂ) * laplaceKernel TJ.T s t‖ ≤
      ‖((1 + s₀) ^ 2 : ℂ) * laplaceKernel TJ.T s₀ t‖ := by
  rw [norm_kernelJ (h0.trans h) ht, norm_kernelJ h0 ht]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  exact TJ.T.deltaIntegral_mono (rate_rd _) (rate_rd _) mem2 (TJ.T.sigma_mem ht)
    (h2.trans (TJ.T.le_sigma t)) fun u _ ↦ rate_mono h0 h u

theorem tendsto_kernelJ {t : ℝ} (ht : t ∈ TJ.T) (h2 : 2 < t) :
    Tendsto (fun s : ℝ ↦ ((1 + s) ^ 2 : ℂ) * laplaceKernel TJ.T s t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hσ := TJ.T.sigma_mem ht
  have hle := TJ.T.le_sigma t
  obtain ⟨w, hw, hw1, hw2, hw3⟩ : ∃ w ∈ TJ.T, 2 < w ∧ w ≤ 3 ∧ w ≤ TJ.T.σ t := by
    rcases le_total t 3 with h | h
    · exact ⟨t, ht, h2, h, hle⟩
    · exact ⟨3, mem3, by norm_num, le_rfl, h.trans hle⟩
  have key : ∀ᶠ s : ℝ in atTop, ‖((1 + s) ^ 2 : ℂ) * laplaceKernel TJ.T s t‖ ≤
      Real.exp (-(w - 2) * s) := by
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [norm_kernelJ hs ht]
    refine Real.exp_le_exp.2 ?_
    have h3 := TJ.D.integral_dense (s : ℂ) TJ_star2 hw (by rw [TJ_pt]; exact_mod_cast hw1.le)
      (by rw [TJ_pt]; norm_num; exact hw2)
    rw [TJ_pt, Complex.ofReal_re, Nat.cast_ofNat] at h3
    have h4 := TJ.T.deltaIntegral_mono (rate_rd 0) (rate_rd s) hw hσ hw3 fun u _ ↦
      rate_mono le_rfl hs u
    have h5 : TJ.T.deltaIntegral (rate 0) w (TJ.T.σ t) = 0 := by
      rw [show rate 0 = fun _ ↦ 0 from funext rate_zero, TJ.T.deltaIntegral_const hw hσ, smul_zero]
    have h6 := TJ.T.deltaIntegral_add_adjacent (rate_rd s) mem2 hw hσ
    unfold rate at h4 h5 h6 ⊢
    linarith
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) key ?_
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))

/-- The part of the transform from `2` on is small. -/
theorem tendsto_tail {f : ℝ → ℂ} {s₀ : ℝ} (h0 : 0 ≤ s₀) (hf : TJ.T.IsRdContinuous f)
    (hs₀ : ConvergesAbs TJ.T f s₀) :
    Tendsto (fun s : ℝ ↦ ∫ t in Ici 2, f t * (((1 + s) ^ 2 : ℂ) * laplaceKernel TJ.T s t)
      ∂TJ.T.deltaMeasure) atTop (𝓝 0) := by
  have hT : ∀ᵐ t ∂TJ.T.deltaMeasure.restrict (Ici 2), t ∈ TJ.T ∧ 2 ≤ t := by
    filter_upwards [ae_restrict_of_ae TJ.T.ae_mem_deltaMeasure, ae_restrict_mem measurableSet_Ici]
      with t h1 h2 using ⟨h1, h2⟩
  have h2 : ∀ᵐ t ∂TJ.T.deltaMeasure.restrict (Ici 2), t ≠ 2 := by
    refine ae_restrict_of_ae ?_
    have h3 : TJ.T.deltaMeasure {2} = 0 := by
      have h4 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
        have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [ENNReal.ofReal_zero] at this
      refine le_antisymm (ge_of_tendsto h4 ?_) zero_le
      filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε hε
      have hmem : 2 + ε ∈ TJ.T := TJ.D.interval 2 TJ_star2
        ⟨by rw [TJ_pt]; push_cast; linarith [hε.1], by rw [TJ_pt]; push_cast; linarith [hε.2]⟩
      have h5 := TJ.T.deltaMeasure_Ico mem2 hmem
      rw [add_sub_cancel_left] at h5
      rw [← h5]
      exact measure_mono (singleton_subset_iff.2 ⟨le_rfl, by linarith [hε.1]⟩)
    exact measure_eq_zero_iff_ae_notMem.1 h3
  rw [show (0 : ℂ) = ∫ _t in Ici (2 : ℝ), (0 : ℂ) ∂TJ.T.deltaMeasure by simp]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ ‖((1 + s₀) ^ 2 : ℂ)‖ * ‖f t * laplaceKernel TJ.T s₀ t‖) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with s hs
    have hrd := hf.mul (BPCh3.isRdContinuous_laplaceKernel mem0 (isRegressive_ofReal hs))
    have hm : AEStronglyMeasurable (fun t ↦ f t * laplaceKernel TJ.T s t) TJ.T.deltaMeasure :=
      (hrd.measurable_indicator.aestronglyMeasurable).congr
        (TJ.T.ae_eq_indicator_deltaMeasure _).symm
    exact (hm.restrict.const_mul ((1 + s) ^ 2 : ℂ)).congr (ae_of_all _ fun t ↦ by ring)
  · filter_upwards [eventually_ge_atTop s₀] with s hs
    filter_upwards [hT] with t ht
    have h3 := norm_kernelJ_anti h0 hs ht.1 ht.2
    have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (f t))
    rw [norm_mul (f t)]
    refine h4.trans (le_of_eq ?_)
    rw [norm_mul, norm_mul (f t)]; ring
  · exact (Integrable.norm (hs₀.mono_set (Ici_subset_Ici.2 zero_le_two))).const_mul _
  · filter_upwards [hT, h2] with t ht ht2
    have := (tendsto_kernelJ ht.1 (lt_of_le_of_ne ht.2 (Ne.symm ht2))).const_mul (f t)
    rwa [mul_zero] at this

/-- If `L{f}(s) = 1/s²` for all large real `s`, then `f(1) = 1`. -/
theorem eq_one_of_hasLaplace {f : ℝ → ℂ} (hf : TJ.T.IsRdContinuous f) {a : ℝ} (ha : 0 ≤ a)
    (hfo : ExpOrder TJ.T a f)
    (h : ∀ᶠ s : ℝ in atTop, HasLaplace TJ.T f s (1 / (s : ℂ) ^ 2)) : f 1 = 1 := by
  have hT : Forward TJ.T := forward (isT0_grainSeq _)
  have hconv : ∀ s > a, ConvergesAbs TJ.T f (s : ℂ) := fun s hs ↦ by
    have h1 : (s : ℂ) ∈ convRegion TJ.T a := by
      rw [TJ_region ha]
      change growth _ _ _ < growth _ _ _
      have e : ∀ x : ℝ, 0 ≤ x → growth grainJ (fun k ↦ (countJ k : ℝ)) (x : ℂ) =
          Real.exp x * (1 + x) ^ 2 := fun x hx ↦ by
        rw [growthJ, Complex.ofReal_re, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [e a ha, e s (ha.trans hs.le)]
      have := Real.exp_lt_exp.2 hs
      gcongr
    exact convergesAbs_of_gap hT ha h1.1 h1.2 hf hfo
  set R : ℝ → ℂ := fun s ↦ ∫ t in Ici 2, f t * (((1 + s) ^ 2 : ℂ) * laplaceKernel TJ.T s t)
      ∂TJ.T.deltaMeasure
  have hR : Tendsto R atTop (𝓝 0) :=
    tendsto_tail (by linarith : 0 ≤ a + 1) hf (hconv _ (by linarith))
  -- the transform, split at `1` and `2`
  have hsplit : ∀ᶠ s : ℝ in atTop,
      ((1 + s) / s : ℂ) ^ 2 = (1 + s) * f 0 + f 1 + R s := by
    filter_upwards [h, eventually_gt_atTop a] with s h1 hs
    have hs0 : 0 < s := ha.trans_lt hs
    have : (BPCh3.atTopT TJ.T).NeBot := (unboundedAbove hT).neBot_atTopT
    have h2 := tendsto_nhds_unique h1.2 (tendsto_deltaIntegral hT (hconv s hs))
    have hreg := isRegressive_ofReal (T := TJ.T) hs0.le
    have hrd := hf.mul (BPCh3.isRdContinuous_laplaceKernel mem0 hreg)
    have hne : (1 + s : ℂ) ≠ 0 := by
      have : ((1 + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      simpa using this
    have h3 : ∫ t in Ico 0 2, f t * laplaceKernel TJ.T s t ∂TJ.T.deltaMeasure =
        f 0 / (1 + s) + f 1 / (1 + s) ^ 2 := by
      rw [← TJ.T.deltaIntegral_of_le _ zero_le_two,
        ← TJ.T.deltaIntegral_add_adjacent hrd mem0 mem1 mem2]
      have e0 := TJ.T.deltaIntegral_sigma (f := fun t ↦ f t * laplaceKernel TJ.T s t) mem0
      have e1 := TJ.T.deltaIntegral_sigma (f := fun t ↦ f t * laplaceKernel TJ.T s t) mem1
      rw [TJ_sigma0, TJ_mu0, one_smul, laplaceKernel_eq mem0 hreg mem0, TJ_sigma0,
        TJ_exp1 hreg] at e0
      rw [TJ_sigma1, TJ_mu1, one_smul, laplaceKernel_eq mem0 hreg mem1, TJ_sigma1,
        TJ_exp2 hreg] at e1
      rw [e0, e1]; simp only [div_eq_mul_inv]
    rw [← Ico_union_Ici_eq_Ici (zero_le_two : (0 : ℝ) ≤ 2), setIntegral_union
      (Set.disjoint_left.2 fun t (h1 : t ∈ Ico (0 : ℝ) 2) (h2 : (2 : ℝ) ≤ t) ↦
        absurd h1.2 (not_lt.2 h2)) measurableSet_Ici
      ((hconv s hs).mono_set Ico_subset_Ici_self)
      ((hconv s hs).mono_set (Ici_subset_Ici.2 zero_le_two)), h3] at h2
    have h4 : R s = (1 + s) ^ 2 * ∫ t in Ici 2, f t * laplaceKernel TJ.T s t
        ∂TJ.T.deltaMeasure := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)
    rw [h4, div_pow, ← mul_one_div, h2]
    field_simp
  have hinv : Tendsto (fun s : ℝ ↦ ((1 + s : ℂ))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ (1 + s)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    refine (h2.congr fun s ↦ ?_).trans (by simp)
    simp
  have hL : Tendsto (fun s : ℝ ↦ ((1 + s) / s : ℂ) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ ↦ (((1 + s) / s : ℝ) : ℂ) ^ 2) atTop (𝓝 (((1 : ℝ) : ℂ) ^ 2)) := by
      refine ((Complex.continuous_ofReal.tendsto 1).comp ?_).pow 2
      have h2 : Tendsto (fun s : ℝ ↦ s⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
        tendsto_inv_atTop_zero.add_const 1
      rw [zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with s hs
      field_simp
    simpa using h1
  have hf0 : f 0 = 0 := by
    have h1 : Tendsto (fun s : ℝ ↦ (((1 + s) / s : ℂ) ^ 2 - f 1 - R s) * (1 + s : ℂ)⁻¹) atTop
        (𝓝 ((1 - f 1 - 0) * 0)) := ((hL.sub_const _).sub hR).mul hinv
    rw [mul_zero] at h1
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
    filter_upwards [hsplit, eventually_gt_atTop 0] with s h2 hs
    have hne : (1 + s : ℂ) ≠ 0 := by
      have : ((1 + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      simpa using this
    rw [h2]; field_simp; ring
  have h1 : Tendsto (fun s : ℝ ↦ ((1 + s) / s : ℂ) ^ 2 - R s) atTop (𝓝 (1 - 0)) := hL.sub hR
  rw [sub_zero] at h1
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
  filter_upwards [hsplit] with s h2
  rw [h2, hf0]; ring

end ErgodicLaplace
