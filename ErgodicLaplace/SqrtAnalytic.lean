/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Mathlib

/-!
# Functions that are locally square roots of analytic functions

The contour `Re_m(z) = c` of Section 5 is the union of the graphs of `Y` and `-Y`, where `Y² = U`
for a function `U` that is locally real analytic. At the points where the contour meets the real
axis, `Y` is only continuous and `Y'` is unbounded. We show that such a `Y` is continuous, is
differentiable outside a countable set, and has a locally integrable derivative.
-/

open Set Filter Topology MeasureTheory

namespace ErgodicLaplace

/-- Near `x₀`, `Y = √U` with `U` real analytic. (`√u = 0` for `u < 0`.) -/
def SqrtAnalyticAt (Y : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∃ U : ℝ → ℝ, AnalyticAt ℝ U x₀ ∧ ∀ᶠ x in 𝓝 x₀, Y x = √(U x)

/-- On each side of a point, an analytic function vanishes or has a constant sign. -/
theorem analytic_sign {U : ℝ → ℝ} {x₀ : ℝ} (hU : AnalyticAt ℝ U x₀) {l : Filter ℝ}
    (hl : l ≤ 𝓝 x₀) (hs : (∀ᶠ x in l, 0 < x - x₀) ∨ ∀ᶠ x in l, x - x₀ < 0) :
    (∀ᶠ x in l, U x = 0) ∨ (∀ᶠ x in l, 0 < U x) ∨ ∀ᶠ x in l, U x < 0 := by
  by_cases h : ∀ᶠ x in 𝓝 x₀, U x = 0
  · exact Or.inl (hl h)
  obtain ⟨n, g, hg, hg0, he⟩ := hU.exists_eventuallyEq_pow_smul_ne_zero_iff.2 h
  have hp : (∀ᶠ x in l, 0 < (x - x₀) ^ n) ∨ ∀ᶠ x in l, (x - x₀) ^ n < 0 := by
    rcases hs with hs | hs
    · exact Or.inl (hs.mono fun x hx ↦ pow_pos hx n)
    · rcases Nat.even_or_odd n with hn | hn
      · exact Or.inl (hs.mono fun x hx ↦ hn.pow_pos hx.ne)
      · exact Or.inr (hs.mono fun x hx ↦ hn.pow_neg hx)
  have hgs : (∀ᶠ x in l, 0 < g x) ∨ ∀ᶠ x in l, g x < 0 := by
    rcases lt_or_gt_of_ne hg0 with h1 | h1
    · exact Or.inr (hl (hg.continuousAt.eventually_lt_const h1))
    · exact Or.inl (hl (hg.continuousAt.eventually_const_lt h1))
  right
  rcases hp with hp | hp <;> rcases hgs with hgs | hgs
  · left; filter_upwards [hp, hgs, hl he] with x h1 h2 h3; rw [h3]; exact mul_pos h1 h2
  · right; filter_upwards [hp, hgs, hl he] with x h1 h2 h3
    rw [h3]; exact mul_neg_of_pos_of_neg h1 h2
  · right; filter_upwards [hp, hgs, hl he] with x h1 h2 h3
    rw [h3]; exact mul_neg_of_neg_of_pos h1 h2
  · left; filter_upwards [hp, hgs, hl he] with x h1 h2 h3
    rw [h3]; exact mul_pos_of_neg_of_neg h1 h2

variable {Y : ℝ → ℝ} {x₀ : ℝ}

theorem SqrtAnalyticAt.continuousAt (h : SqrtAnalyticAt Y x₀) : ContinuousAt Y x₀ := by
  obtain ⟨U, hU, he⟩ := h
  exact (hU.continuousAt.sqrt).congr (he.mono fun x hx ↦ hx.symm)

/-- On each side of a point, `Y` is differentiable with a derivative of constant sign. -/
theorem SqrtAnalyticAt.deriv_sign (h : SqrtAnalyticAt Y x₀) {l : Filter ℝ} (hl : l ≤ 𝓝 x₀)
    (hs : (∀ᶠ x in l, 0 < x - x₀) ∨ ∀ᶠ x in l, x - x₀ < 0) :
    (∀ᶠ x in l, DifferentiableAt ℝ Y x) ∧
      ((∀ᶠ x in l, 0 ≤ deriv Y x) ∨ ∀ᶠ x in l, deriv Y x ≤ 0) := by
  obtain ⟨U, hU, he⟩ := h
  have he' := hl he.eventually_nhds
  have hA := hl hU.eventually_analyticAt
  -- if `√U` vanishes near the point, so do `Y` and its derivative
  have key0 : (∀ᶠ x in l, ∀ᶠ y in 𝓝 x, U y ≤ 0) → (∀ᶠ x in l, DifferentiableAt ℝ Y x) ∧
      ((∀ᶠ x in l, 0 ≤ deriv Y x) ∨ ∀ᶠ x in l, deriv Y x ≤ 0) := fun h0 ↦ by
    have h1 : ∀ᶠ x in l, Y =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [he', h0] with x h1 h2
      filter_upwards [h1, h2] with y h3 h4
      rw [h3, Real.sqrt_eq_zero_of_nonpos h4]
    exact ⟨h1.mono fun x hx ↦ (differentiableAt_const _).congr_of_eventuallyEq hx,
      Or.inl (h1.mono fun x hx ↦ by rw [hx.deriv_eq, deriv_const])⟩
  rcases analytic_sign hU hl hs with h0 | h0 | h0
  · by_cases hz : ∀ᶠ x in 𝓝 x₀, U x = 0
    · exact key0 (hl (hz.eventually_nhds.mono fun x hx ↦ hx.mono fun y hy ↦ hy.le))
    · have hne : ∀ᶠ x in l, U x ≠ 0 := by
        have h1 := eventually_nhdsWithin_iff.1
          (hU.eventually_eq_zero_or_eventually_ne_zero.resolve_left hz)
        rcases hs with hs | hs <;> filter_upwards [hl h1, hs] with x h2 h3 <;>
          exact h2 (by rintro rfl; simp at h3)
      have : l = ⊥ := by
        rw [← empty_mem_iff_bot]; filter_upwards [h0, hne] with x h1 h2 using h2 h1
      subst this
      simp
  · have hd : ∀ᶠ x in l, HasDerivAt Y (deriv U x / (2 * √(U x))) x := by
      filter_upwards [he', hA, h0] with x h1 h2 h3
      exact (h2.differentiableAt.hasDerivAt.sqrt h3.ne').congr_of_eventuallyEq h1
    refine ⟨hd.mono fun x hx ↦ hx.differentiableAt, ?_⟩
    rcases analytic_sign hU.deriv hl hs with h1 | h1 | h1
    · left; filter_upwards [hd, h1] with x h2 h3; rw [h2.deriv, h3]; simp
    · left; filter_upwards [hd, h1] with x h2 h3; rw [h2.deriv]; positivity
    · right; filter_upwards [hd, h1] with x h2 h3
      rw [h2.deriv]; exact div_nonpos_of_nonpos_of_nonneg h3.le (by positivity)
  · refine key0 ?_
    filter_upwards [h0, hA] with x h1 h2
    exact (h2.continuousAt.eventually_lt_const h1).mono fun y hy ↦ hy.le

/-- `Y'` is integrable near `x₀`. -/
theorem SqrtAnalyticAt.integrableAtFilter (h : ∀ x, SqrtAnalyticAt Y x) (x₀ : ℝ) :
    IntegrableAtFilter (deriv Y) (𝓝 x₀) := by
  have hc : Continuous Y := continuous_iff_continuousAt.2 fun x ↦ (h x).continuousAt
  have key : ∀ a b : ℝ, (∀ x ∈ Ioo a b, DifferentiableAt ℝ Y x) →
      ((∀ x ∈ Ioo a b, 0 ≤ deriv Y x) ∨ ∀ x ∈ Ioo a b, deriv Y x ≤ 0) →
      IntegrableOn (deriv Y) (Ioo a b) := by
    intro a b hd hs
    rcases hs with hs | hs
    · exact (intervalIntegral.integrableOn_deriv_of_nonneg hc.continuousOn
        (fun x hx ↦ (hd x hx).hasDerivAt) hs).mono_set Ioo_subset_Ioc_self
    · have := (intervalIntegral.integrableOn_deriv_of_nonneg hc.neg.continuousOn
        (fun x hx ↦ (hd x hx).hasDerivAt.neg) (fun x hx ↦ neg_nonneg.2 (hs x hx))).mono_set
        Ioo_subset_Ioc_self
      simpa using this.neg
  have hR : ∃ b > x₀, IntegrableOn (deriv Y) (Ioo x₀ b) := by
    obtain ⟨h1, h2⟩ := (h x₀).deriv_sign (l := 𝓝[>] x₀) nhdsWithin_le_nhds
      (Or.inl (by filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.2 hx))
    obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    rcases h2 with h2 | h2 <;> obtain ⟨b₂, hb₂, hb₂'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
    · exact ⟨min b b₂, lt_min hb hb₂, key _ _
        (fun x hx ↦ hb' ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩)
        (Or.inl fun x hx ↦ hb₂' ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩)⟩
    · exact ⟨min b b₂, lt_min hb hb₂, key _ _
        (fun x hx ↦ hb' ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩)
        (Or.inr fun x hx ↦ hb₂' ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩)⟩
  have hL : ∃ a < x₀, IntegrableOn (deriv Y) (Ioo a x₀) := by
    obtain ⟨h1, h2⟩ := (h x₀).deriv_sign (l := 𝓝[<] x₀) nhdsWithin_le_nhds
      (Or.inr (by filter_upwards [self_mem_nhdsWithin] with x hx using sub_neg.2 hx))
    obtain ⟨b, hb, hb'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h1
    rcases h2 with h2 | h2 <;> obtain ⟨b₂, hb₂, hb₂'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h2
    · exact ⟨max b b₂, max_lt hb hb₂, key _ _
        (fun x hx ↦ hb' ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩)
        (Or.inl fun x hx ↦ hb₂' ⟨(le_max_right _ _).trans_lt hx.1, hx.2⟩)⟩
    · exact ⟨max b b₂, max_lt hb hb₂, key _ _
        (fun x hx ↦ hb' ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩)
        (Or.inr fun x hx ↦ hb₂' ⟨(le_max_right _ _).trans_lt hx.1, hx.2⟩)⟩
  obtain ⟨b, hb, hb'⟩ := hR
  obtain ⟨a, ha, ha'⟩ := hL
  refine ⟨Ioo a b, Ioo_mem_nhds ha hb, ?_⟩
  have h1 : Ioo a b ⊆ Ioo a x₀ ∪ {x₀} ∪ Ioo x₀ b := fun x hx ↦ by
    rcases lt_trichotomy x x₀ with h | h | h
    exacts [Or.inl (Or.inl ⟨hx.1, h⟩), Or.inl (Or.inr h), Or.inr ⟨h, hx.2⟩]
  exact ((ha'.union (integrableOn_singleton (by simp)
    (by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top))).union hb').mono_set h1

theorem SqrtAnalyticAt.continuous (h : ∀ x, SqrtAnalyticAt Y x) : Continuous Y :=
  continuous_iff_continuousAt.2 fun x ↦ (h x).continuousAt

theorem SqrtAnalyticAt.intervalIntegrable (h : ∀ x, SqrtAnalyticAt Y x) (a b : ℝ) :
    IntervalIntegrable (deriv Y) volume a b := by
  have h1 : LocallyIntegrable (deriv Y) := fun x ↦ SqrtAnalyticAt.integrableAtFilter h x
  exact (intervalIntegrable_iff' (by simp)).2 (h1.integrableOn_isCompact isCompact_uIcc)

/-- A property that holds near every point, except possibly at the point, holds outside a countable
set. -/
theorem countable_of_punctured {P : ℝ → Prop} (h1 : ∀ x₀, ∀ᶠ x in 𝓝[≠] x₀, P x) :
    {x | ¬P x}.Countable := by
  choose V hV hV' using fun x₀ ↦ (mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h1 x₀))
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds hV
  refine hs.mono fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ x : x ∈ ⋃ x ∈ s, V x)
  by_contra hne
  exact hx (hV' y ⟨hxy, fun h ↦ hne (by rwa [mem_singleton_iff.1 h])⟩)

theorem eventually_punctured {P : ℝ → Prop} {x₀ : ℝ}
    (h : ∀ l ≤ 𝓝 x₀, ((∀ᶠ x in l, 0 < x - x₀) ∨ ∀ᶠ x in l, x - x₀ < 0) → ∀ᶠ x in l, P x) :
    ∀ᶠ x in 𝓝[≠] x₀, P x := by
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  exact ⟨h _ nhdsWithin_le_nhds
      (Or.inr (by filter_upwards [self_mem_nhdsWithin] with x hx using sub_neg.2 hx)),
    h _ nhdsWithin_le_nhds
      (Or.inl (by filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.2 hx))⟩

/-- `Y` is differentiable outside a countable set. -/
theorem SqrtAnalyticAt.countable (h : ∀ x, SqrtAnalyticAt Y x) :
    {x | ¬DifferentiableAt ℝ Y x}.Countable :=
  countable_of_punctured fun x₀ ↦ eventually_punctured fun _ hl hs ↦ ((h x₀).deriv_sign hl hs).1

/-- Apart from the points near which `Y` vanishes, the zeros of `Y` form a countable set. -/
theorem SqrtAnalyticAt.countable_zero (h : ∀ x, SqrtAnalyticAt Y x) :
    {x | ¬(Y x = 0 → Y =ᶠ[𝓝 x] fun _ ↦ 0)}.Countable := by
  refine countable_of_punctured fun x₀ ↦ ?_
  obtain ⟨U, hU, he⟩ := h x₀
  have key : (∀ᶠ x in 𝓝[≠] x₀, U x ≠ 0) → ∀ᶠ x in 𝓝[≠] x₀, Y x = 0 → Y =ᶠ[𝓝 x] fun _ ↦ 0 :=
    fun h1 ↦ by
      filter_upwards [h1, nhdsWithin_le_nhds he.eventually_nhds,
        nhdsWithin_le_nhds hU.eventually_analyticAt] with x h2 h3 h4 h5
      rw [h3.self_of_nhds, Real.sqrt_eq_zero'] at h5
      filter_upwards [h3, h4.continuousAt.eventually_lt_const (lt_of_le_of_ne h5 h2)] with y h6 h7
      rw [h6, Real.sqrt_eq_zero_of_nonpos h7.le]
  rcases hU.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · filter_upwards [nhdsWithin_le_nhds he.eventually_nhds,
      nhdsWithin_le_nhds h1.eventually_nhds] with x h3 h4 _
    filter_upwards [h3, h4] with y h6 h7
    rw [h6, h7, Real.sqrt_zero]
  · exact key h1

end ErgodicLaplace
