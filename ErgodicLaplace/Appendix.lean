/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Mathlib
import TimeScales

/-!
# The Appendix: delta derivatives and antiderivatives

## Main statements

* `appendix_quotient`: at a left-dense and right-scattered point the printed difference quotient
  `(f(σ(s)) - f(t))/(σ(s) - t)` can have a limit different from `f^Δ(t)`.
* `appendix_rd_antiderivative`: right-dense continuous functions have antiderivatives.
* `appendix_no_antiderivative`: a regulated function on `ℝ` without an antiderivative.
* `appendix_pre_antiderivative`: for a regulated `f` there is a continuous `F` with `F^Δ = f` except
  at countably many points `t`, all with `σ(t) = t`.
-/

open Set Filter Topology MeasureTheory TimeScale

namespace ErgodicLaplace

/-! ### The printed difference quotient -/

/-- `T = (-∞, 0] ∪ {1}`. The point `0` is left-dense and right-scattered. -/
def TA : TimeScale where
  carrier := Iic 0 ∪ {1}
  isClosed' := isClosed_Iic.union isClosed_singleton
  nonempty' := ⟨0, Or.inl (mem_Iic.2 le_rfl)⟩

theorem mem_TA {t : ℝ} : t ∈ TA ↔ t ≤ 0 ∨ t = 1 := Iff.rfl

theorem sigma_TA_zero : TA.σ 0 = 1 := by
  rw [TA.sigma_eq_sInf ⟨1, mem_TA.2 (Or.inr rfl), one_pos⟩]
  have h : {s : ℝ | s ∈ TA ∧ 0 < s} = {1} := by
    ext s
    simp only [mem_ofPred_eq, mem_TA, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2.not_ge, fun h ↦ ⟨Or.inr h, h ▸ one_pos⟩⟩
  rw [h, csInf_singleton]

theorem sigma_TA_neg {s : ℝ} (hs : s < 0) : TA.σ s = s := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (TA.le_sigma s)
  exact (TA.sigma_le_of_lt (s := min (s + ε) 0) (mem_TA.2 (Or.inl (min_le_right _ _)))
    (lt_min (by linarith) hs)).trans (min_le_left _ _)

/-- **Appendix, the delta derivative.** At the point `0` of `T = (-∞, 0] ∪ {1}`, which is left-dense
and right-scattered, the function `f` with `f(1) = 1` and `f = 0` elsewhere has the delta derivative
`1`, but the printed quotient `(f(σ(s)) - f(0))/(σ(s) - 0)` tends to `0`. The printed quotient gives
the derivative from the left. -/
theorem appendix_quotient :
    let f : ℝ → ℝ := fun s ↦ if s = 1 then 1 else 0
    TA.IsLeftDense 0 ∧ TA.IsRightScattered 0 ∧ TA.HasDeltaDerivAt f 1 0 ∧
      Tendsto (fun s ↦ (f (TA.σ s) - f 0) / (TA.σ s - 0)) (𝓝[(TA : Set ℝ) \ {0}] 0) (𝓝 0) := by
  intro f
  have h0 : (0 : ℝ) ∈ TA := mem_TA.2 (Or.inl le_rfl)
  have hrs : TA.IsRightScattered 0 := ⟨h0, by rw [sigma_TA_zero]; exact one_pos⟩
  have hlt : ∀ᶠ s in 𝓝 (0 : ℝ), s < 1 := eventually_lt_nhds one_pos
  refine ⟨(TA.isLeftDense_iff h0).2 fun ε hε ↦ ⟨-ε / 2, mem_TA.2 (Or.inl (by linarith)),
    by linarith, by linarith⟩, hrs, ?_, ?_⟩
  · rw [TA.hasDeltaDerivAt_iff_of_isRightScattered hrs]
    constructor
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_ |>.continuousWithinAt
      filter_upwards [hlt] with s hs
      simp [f, hs.ne]
    · simp [f, TimeScale.μ, sigma_TA_zero]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt] with s hs h1
    have h2 : s < 0 := lt_of_le_of_ne ((mem_TA.1 hs.1).resolve_right h1.ne) hs.2
    rw [sigma_TA_neg h2]
    simp [f, h1.ne]

/-! ### Antiderivatives -/

variable {T : TimeScale} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]

/-- **Appendix**: every right-dense continuous function has an antiderivative. -/
theorem appendix_rd_antiderivative {f : ℝ → E} (hf : T.IsRdContinuous f) :
    ∃ F : ℝ → E, ∀ t ∈ T, T.HasDeltaDerivAt F (f t) t := by
  obtain ⟨t₀, ht₀⟩ := T.nonempty
  exact ⟨_, fun t ht ↦ T.hasDeltaDerivAt_deltaIntegral hf ht₀ ht⟩

/-- **Appendix**: a regulated function need not have an antiderivative. On `ℝ` the function that is
`1` at `0` and `0` elsewhere is regulated, and by Darboux's theorem it is not a derivative. -/
theorem appendix_no_antiderivative :
    let f : ℝ → ℝ := fun s ↦ if s = 0 then 1 else 0
    reals.IsRegulated f ∧ ¬∃ F : ℝ → ℝ, ∀ t ∈ reals, reals.HasDeltaDerivAt F (f t) t := by
  intro f
  have key : ∀ t : ℝ, Tendsto f (𝓝[≠] t) (𝓝 0) := fun t ↦ by
    refine tendsto_const_nhds.congr' ?_
    have h : ∀ᶠ s in 𝓝[≠] t, s ≠ 0 := by
      rcases eq_or_ne t 0 with rfl | ht
      · exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds ht)
    filter_upwards [h] with s hs
    simp [f, hs]
  refine ⟨⟨fun t _ ↦ ⟨0, (key t).mono_left (nhdsWithin_mono t fun s hs ↦ hs.2.ne')⟩,
    fun t _ ↦ ⟨0, (key t).mono_left (nhdsWithin_mono t fun s hs ↦ hs.2.ne)⟩⟩, ?_⟩
  rintro ⟨F, hF⟩
  have h1 := ordConnected_univ.image_hasDerivWithinAt (f := F) (f' := f) fun x _ ↦
    ((hasDeltaDerivAt_reals_iff).1 (hF x (mem_reals x))).hasDerivWithinAt
  have h2 : (1 / 2 : ℝ) ∈ f '' univ := h1.out (x := 0) (y := 1) ⟨1, mem_univ _, by simp [f]⟩
    ⟨0, mem_univ _, by simp [f]⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨x, -, hx⟩ := h2
  simp only [f] at hx
  split_ifs at hx <;> norm_num at hx

/-! ### Regulated functions -/

/-- The points with `σ(t) = t` at which `f` is not continuous. -/
def badSet (T : TimeScale) (f : ℝ → E) : Set ℝ :=
  {t | t ∈ T ∧ T.σ t = t ∧ ¬ContinuousWithinAt f (T : Set ℝ) t}

omit [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace E] in
/-- Next to every point of `T`, on each side, a regulated function varies by less than `ε`. -/
theorem exists_small_variation {f : ℝ → E} (hf : T.IsRegulated f) {x : ℝ} (hx : x ∈ T) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, (∀ u ∈ T, ∀ w ∈ T, u ∈ Ioo x (x + δ) → w ∈ Ioo x (x + δ) →
      ‖f u - f w‖ < ε) ∧ ∀ u ∈ T, ∀ w ∈ T, u ∈ Ioo (x - δ) x → w ∈ Ioo (x - δ) x →
      ‖f u - f w‖ < ε := by
  have hr : ∃ δ > 0, ∀ u ∈ T, ∀ w ∈ T, u ∈ Ioo x (x + δ) → w ∈ Ioo x (x + δ) →
      ‖f u - f w‖ < ε := by
    by_cases h : T.IsRightDense x
    · obtain ⟨l, hl⟩ := hf.exists_right_limit x h
      have h1 := (Metric.tendsto_nhds.1 hl) (ε / 2) (half_pos hε)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
      obtain ⟨δ, hδ, h1⟩ := h1
      refine ⟨δ, hδ, fun u hu w hw hu' hw' ↦ ?_⟩
      have h2 : ∀ u ∈ T, u ∈ Ioo x (x + δ) → dist (f u) l < ε / 2 := fun u hu hu' ↦
        h1 (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hu'.1)]; linarith [hu'.2]) ⟨hu, hu'.1⟩
      rw [← dist_eq_norm]
      exact (dist_triangle_right _ _ l).trans_lt (by linarith [h2 u hu hu', h2 w hw hw'])
    · have h1 := T.eventually_le_of_not_isRightDense hx h
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
      obtain ⟨δ, hδ, h1⟩ := h1
      refine ⟨δ, hδ, fun u hu w _ hu' _ ↦ absurd hu'.1 (not_lt.2 (h1 ?_ hu))⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hu'.1)]; linarith [hu'.2]
  have hl : ∃ δ > 0, ∀ u ∈ T, ∀ w ∈ T, u ∈ Ioo (x - δ) x → w ∈ Ioo (x - δ) x →
      ‖f u - f w‖ < ε := by
    by_cases h : T.IsLeftDense x
    · obtain ⟨l, hl⟩ := hf.exists_left_limit x h
      have h1 := (Metric.tendsto_nhds.1 hl) (ε / 2) (half_pos hε)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
      obtain ⟨δ, hδ, h1⟩ := h1
      refine ⟨δ, hδ, fun u hu w hw hu' hw' ↦ ?_⟩
      have h2 : ∀ u ∈ T, u ∈ Ioo (x - δ) x → dist (f u) l < ε / 2 := fun u hu hu' ↦
        h1 (by rw [Real.dist_eq, abs_of_neg (sub_neg.2 hu'.2)]; linarith [hu'.1]) ⟨hu, hu'.2⟩
      rw [← dist_eq_norm]
      exact (dist_triangle_right _ _ l).trans_lt (by linarith [h2 u hu hu', h2 w hw hw'])
    · have h1 := T.eventually_ge_of_not_isLeftDense hx h
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
      obtain ⟨δ, hδ, h1⟩ := h1
      refine ⟨δ, hδ, fun u hu w _ hu' _ ↦ absurd hu'.2 (not_lt.2 (h1 ?_ hu))⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hu'.2)]; linarith [hu'.1]
  obtain ⟨δ₁, h1, h1'⟩ := hr
  obtain ⟨δ₂, h2, h2'⟩ := hl
  refine ⟨min δ₁ δ₂, lt_min h1 h2, fun u hu w hw hu' hw' ↦ h1' u hu w hw
    ⟨hu'.1, hu'.2.trans_le (by gcongr; exact min_le_left _ _)⟩
    ⟨hw'.1, hw'.2.trans_le (by gcongr; exact min_le_left _ _)⟩,
    fun u hu w hw hu' hw' ↦ h2' u hu w hw
    ⟨lt_of_le_of_lt (by gcongr; exact min_le_right _ _) hu'.1, hu'.2⟩
    ⟨lt_of_le_of_lt (by gcongr; exact min_le_right _ _) hw'.1, hw'.2⟩⟩

omit [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace E] in
/-- A regulated function is discontinuous only at countably many points with `σ(t) = t`. -/
theorem countable_badSet {f : ℝ → E} (hf : T.IsRegulated f) : (badSet T f).Countable := by
  set A : ℕ → Set ℝ := fun n ↦ {t | t ∈ T ∧
    ¬∀ᶠ s in 𝓝[(T : Set ℝ)] t, ‖f s - f t‖ < 1 / ((n : ℝ) + 1)}
  have hsub : badSet T f ⊆ ⋃ n, A n := by
    rintro t ⟨ht, -, hc⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhds] at hc
    push Not at hc
    obtain ⟨ε, hε, hc⟩ := hc
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.2 ⟨n, ht, fun h ↦ ?_⟩
    obtain ⟨s, h1, h2⟩ := (hc.and_eventually h).exists
    rw [dist_eq_norm] at h1
    linarith
  refine Countable.mono hsub (countable_iUnion fun n ↦ ?_)
  -- the points of `A n` are isolated
  have hiso : ∀ x : ℝ, ∃ U ∈ 𝓝 x, A n ∩ U ⊆ {x} := fun x ↦ by
    by_cases hx : x ∈ T
    · obtain ⟨δ, hδ, h1, h2⟩ := exists_small_variation hf hx
        (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
      refine ⟨Ioo (x - δ) (x + δ), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
      rintro t ⟨⟨ht, hA⟩, ht'⟩
      by_contra hne
      refine hA ?_
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioo_mem_nhds ht'.1 hlt)] with s hs hs'
        exact h2 s hs t ht hs' ⟨ht'.1, hlt⟩
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioo_mem_nhds hgt ht'.2)] with s hs hs'
        exact h1 s hs t ht hs' ⟨hgt, ht'.2⟩
    · exact ⟨(T : Set ℝ)ᶜ, T.isClosed.isOpen_compl.mem_nhds hx, fun t ht ↦ absurd ht.1.1 ht.2⟩
  choose U hU hUA using hiso
  obtain ⟨S, hS, hcov⟩ := TopologicalSpace.countable_cover_nhds hU
  refine hS.mono fun t ht ↦ ?_
  obtain ⟨x, hx, htx⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ t : t ∈ ⋃ x ∈ S, U x)
  rw [hUA x ⟨ht, htx⟩]
  exact hx

omit [NormedSpace ℝ E] [SecondCountableTopology E] [CompleteSpace E] in
theorem measurable_indicator_of_isRegulated {f : ℝ → E} (hf : T.IsRegulated f) :
    Measurable ((T : Set ℝ).indicator f) := by
  have hN : (T.rightScatteredSet ∪ badSet T f).Countable :=
    T.countable_rightScatteredSet.union (countable_badSet hf)
  set S : Set ℝ := (T : Set ℝ) \ (T.rightScatteredSet ∪ badSet T f)
  have hSm : MeasurableSet S := T.isClosed.measurableSet.diff hN.measurableSet
  have hcont : ContinuousOn f S := fun t ⟨ht, hn⟩ ↦ by
    rw [mem_union, not_or] at hn
    have hσ := (T.sigma_eq_self_or_isRightScattered ht).resolve_right hn.1
    have : ContinuousWithinAt f (T : Set ℝ) t := by
      by_contra h; exact hn.2 ⟨ht, hσ, h⟩
    exact this.mono sdiff_subset
  classical
  have h1 : Measurable (S.piecewise f 0) := hcont.measurable_piecewise continuousOn_const hSm
  refine h1.measurable_of_countable_ne (hN.mono fun t ht ↦ ?_)
  by_contra hn
  refine ht ?_
  by_cases hT : t ∈ (T : Set ℝ)
  · rw [indicator_of_mem hT, piecewise_eq_of_mem _ _ _ (show t ∈ S from ⟨hT, hn⟩)]
  · rw [indicator_of_notMem hT, piecewise_eq_of_notMem _ _ _ fun h : t ∈ S ↦ hT h.1]; rfl

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem integrableOn_of_isRegulated {f : ℝ → E} (hf : T.IsRegulated f) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) : IntegrableOn f (Ico a b) T.deltaMeasure := by
  have : IsFiniteMeasure (T.deltaMeasure.restrict (Ico a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact T.deltaMeasure_Ico_lt_top ha hb⟩
  have hm : AEStronglyMeasurable f (T.deltaMeasure.restrict (Ico a b)) :=
    (measurable_indicator_of_isRegulated hf).stronglyMeasurable.aestronglyMeasurable.congr
      (ae_restrict_of_ae (T.ae_eq_indicator_deltaMeasure f).symm)
  obtain ⟨M, _, hM⟩ := hf.exists_norm_le_on_Icc a b
  refine Integrable.of_bound hm M ?_
  filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure, ae_restrict_mem measurableSet_Ico]
    with t h1 h2
  exact hM t ⟨h1, Ico_subset_Icc_self h2⟩

omit [CompleteSpace E] in
theorem sub_deltaIntegral {f : ℝ → E} (hf : T.IsRegulated f) {a b c : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) : T.deltaIntegral f a c - T.deltaIntegral f a b = T.deltaIntegral f b c := by
  have hmono : ∀ x y z : ℝ, x ∈ T → y ∈ T → z ∈ T → x ≤ y → y ≤ z →
      T.deltaIntegral f x y + T.deltaIntegral f y z = T.deltaIntegral f x z := by
    intro x y z hx hy hz hxy hyz
    have hd : Disjoint (Ico x y) (Ico y z) :=
      disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h2.1 h1.2
    rw [T.deltaIntegral_of_le f hxy, T.deltaIntegral_of_le f hyz, T.deltaIntegral_of_le f
      (hxy.trans hyz), ← setIntegral_union hd measurableSet_Ico (integrableOn_of_isRegulated hf hx
        hy)
      (integrableOn_of_isRegulated hf hy hz), Ico_union_Ico_eq_Ico hxy hyz]
  have hs := fun x y ↦ T.deltaIntegral_symm f x y
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · rw [← hmono a b c ha hb hc h1 h2]; abel
  · obtain rfl : a = c := le_antisymm (h1.trans h2) h3
    obtain rfl : a = b := le_antisymm h1 h2
    simp
  · rw [← hmono a c b ha hc hb h3 h2, hs c b]; abel
  · rw [hs c a, hs c b, ← hmono c a b hc ha hb h3 h1]; abel
  · rw [hs b a, ← hmono b a c hb ha hc h1 h3]; abel
  · rw [hs c a, hs b a, ← hmono b c a hb hc ha h2 h3]; abel
  · obtain rfl : b = a := le_antisymm h1 (h3.trans h2)
    obtain rfl : b = c := le_antisymm h3 h2
    simp
  · rw [hs c a, hs b a, hs c b, ← hmono c b a hc hb ha h2 h1]; abel

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
/-- The integral over `[s, t]` or `[t, s]` is at most `M |t - s|`. -/
theorem norm_deltaIntegral_le' {f : ℝ → E} {s t M δ : ℝ} (hs : s ∈ T) (ht : t ∈ T)
    (hst : |s - t| < δ) (hM : ∀ u ∈ T, |u - t| < δ → ‖f u‖ ≤ M) :
    ‖T.deltaIntegral f s t‖ ≤ M * |t - s| := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hst
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact T.norm_deltaIntegral_le_of_norm_le hs ht h fun u ⟨hu, hu1, hu2⟩ ↦
      hM u hu (abs_lt.2 ⟨by linarith, by linarith⟩)
  · rw [T.deltaIntegral_symm, norm_neg, abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    exact T.norm_deltaIntegral_le_of_norm_le ht hs h fun u ⟨hu, hu1, hu2⟩ ↦
      hM u hu (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- **Appendix**: for every regulated `f` there is a continuous `F` with `F^Δ(t) = f(t)` at all
points of `T` except for countably many, and these have `σ(t) = t`. -/
theorem appendix_pre_antiderivative {f : ℝ → E} (hf : T.IsRegulated f) :
    ∃ (F : ℝ → E) (N : Set ℝ), N.Countable ∧ (∀ t ∈ N, t ∈ T ∧ T.σ t = t) ∧
      ContinuousOn F T ∧ ∀ t ∈ T, t ∉ N → T.HasDeltaDerivAt F (f t) t := by
  obtain ⟨t₀, ht₀⟩ := T.nonempty
  have hcont : ContinuousOn (fun s ↦ T.deltaIntegral f t₀ s) T := fun t ht ↦ by
    obtain ⟨M, hM, hb⟩ := hf.exists_norm_le_on_Icc (t - 1) (t + 1)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / (M + 1)), by positivity, fun s hs hst ↦ ?_⟩
    rw [Real.dist_eq] at hst
    have h1 := norm_deltaIntegral_le' (f := f) (M := M) hs ht (hst.trans_le (min_le_left _ _))
      fun u hu hut ↦ hb u ⟨hu, by linarith [(abs_lt.1 hut).1], by linarith [(abs_lt.1 hut).2]⟩
    rw [dist_comm, dist_eq_norm, sub_deltaIntegral hf ht₀ hs ht]
    have h2 := hst.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    rw [abs_sub_comm] at h1
    nlinarith [abs_nonneg (s - t)]
  refine ⟨_, badSet T f, countable_badSet hf, fun t ht ↦ ⟨ht.1, ht.2.1⟩, hcont, fun t ht hN ↦ ?_⟩
  rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
  · have hc : ContinuousWithinAt f (T : Set ℝ) t := by
      by_contra h; exact hN ⟨ht, hσ, h⟩
    intro ε hε
    rw [Metric.continuousWithinAt_iff] at hc
    obtain ⟨δ, hδ, hball⟩ := hc ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun s hst hs ↦ ?_⟩
    rw [Real.dist_eq] at hst
    have hsub : T.deltaIntegral f s t - (t - s) • f t = T.deltaIntegral (fun u ↦ f u - f t) s t :=
      by
      rw [← T.deltaIntegral_const hs ht (f t)]
      have hi : ∀ {a b : ℝ}, a ∈ T → b ∈ T → ∫ u in Ico a b, (f u - f t) ∂T.deltaMeasure =
          (∫ u in Ico a b, f u ∂T.deltaMeasure) - ∫ _u in Ico a b, f t ∂T.deltaMeasure :=
        fun ha hb ↦ integral_sub (integrableOn_of_isRegulated hf ha hb)
          ((isRdContinuous_const T (f t)).integrableOn_Ico ha hb)
      rcases le_total s t with h | h
      · rw [T.deltaIntegral_of_le _ h, T.deltaIntegral_of_le _ h, T.deltaIntegral_of_le _ h,
        hi hs ht]
      · rw [T.deltaIntegral_symm _ t s, T.deltaIntegral_symm _ t s, T.deltaIntegral_symm _ t s,
          T.deltaIntegral_of_le _ h, T.deltaIntegral_of_le _ h, T.deltaIntegral_of_le _ h, hi ht hs]
        abel
    rw [hσ, sub_deltaIntegral hf ht₀ hs ht, hsub]
    exact norm_deltaIntegral_le' hs ht hst fun u hu hut ↦
      (dist_eq_norm (f u) (f t) ▸ hball hu (by rwa [Real.dist_eq])).le
  · rw [T.hasDeltaDerivAt_iff_of_isRightScattered hrs]
    refine ⟨hcont t ht, ?_⟩
    rw [sub_deltaIntegral hf ht₀ ht (T.sigma_mem ht), T.deltaIntegral_sigma f ht, smul_smul,
      inv_mul_cancel₀ hrs.mu_pos.ne', one_smul]

end ErgodicLaplace
