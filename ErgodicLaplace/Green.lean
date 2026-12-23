/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Mathlib

/-!
# Cauchy's theorem between two graphs

For a holomorphic `h` and functions `W₁ ≤ W₂` of a real variable, the integrals of `h` over the
graphs of `W₁` and `W₂` differ by the integrals over the vertical segments at both ends. The graphs
only have to be continuous, differentiable outside a countable set, and of integrable slope.
-/

open Set Filter Topology MeasureTheory Metric

open Complex (I)

namespace ErgodicLaplace

/-- The integral of `h dz` over the vertical segment from `x + i W₁(x)` to `x + i W₂(x)`. -/
noncomputable def slab (h : ℂ → ℂ) (W₁ W₂ : ℝ → ℝ) (x : ℝ) : ℂ :=
  I * ∫ t in W₁ x..W₂ x, h (x + t * I)

variable {h : ℂ → ℂ}

/-- A primitive near a point. -/
theorem exists_primitive {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀) :
    ∃ r > 0, ∃ P : ℂ → ℂ, DifferentiableOn ℂ h (ball z₀ r) ∧
      ∀ z ∈ ball z₀ r, HasDerivAt P (h z) z := by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 hh.eventually_analyticAt
  have hd : DifferentiableOn ℂ h (ball z₀ r) := fun z hz ↦
    (h1 z hz).differentiableAt.differentiableWithinAt
  obtain ⟨P, hP⟩ := hd.isExactOn_ball
  exact ⟨r, hr, P, hd, hP⟩

/-- The integral over a short vertical segment, in terms of a primitive. -/
theorem vertical_eq_sub {z₀ : ℂ} {r : ℝ} {P : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball z₀ r))
    (hP : ∀ z ∈ ball z₀ r, HasDerivAt P (h z) z) {x u v : ℝ} (hu : (x + u * I : ℂ) ∈ ball z₀ r)
    (hv : (x + v * I : ℂ) ∈ ball z₀ r) :
    I * ∫ t in u..v, h (x + t * I) = P (x + v * I) - P (x + u * I) := by
  have hseg : ∀ t ∈ uIcc u v, (x + t * I : ℂ) ∈ ball z₀ r := fun t ht ↦ by
    have h1 := (convex_ball z₀ r).segment_subset hu hv
    rw [← segment_eq_uIcc] at ht
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := ht
    refine h1 ⟨a, b, ha, hb, hab, ?_⟩
    simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    have : (a : ℂ) + b = 1 := by exact_mod_cast hab
    linear_combination (x : ℂ) * this
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ P (x + t * I))
    (fun t ht ↦ ?_) (ContinuousOn.intervalIntegrable ?_)
  · have h2 : HasDerivAt (fun t : ℝ ↦ (x + t * I : ℂ)) I t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (x : ℂ)
    have h4 := (hP _ (hseg t ht)).scomp_of_eq t h2 rfl
    rw [smul_eq_mul] at h4
    exact h4
  · have h3 : ContinuousOn (fun t : ℝ ↦ h (x + t * I)) (uIcc u v) :=
      hd.continuousOn.comp (f := fun t : ℝ ↦ (x + t * I : ℂ)) (by fun_prop) hseg
    exact h3.const_mul I

/-- The integral over the vertical segment between `W(x₀)` and `W(x)`, near `x₀`. -/
theorem vertical_short {W : ℝ → ℝ} {x₀ : ℝ} (hh : AnalyticAt ℂ h (x₀ + W x₀ * I))
    (hW : ContinuousAt W x₀) :
    ContinuousAt (fun x : ℝ ↦ I * ∫ t in W x₀..W x, h (x + t * I)) x₀ ∧
      ∀ w, HasDerivAt W w x₀ → HasDerivAt (fun x : ℝ ↦ I * ∫ t in W x₀..W x, h (x + t * I))
        (h (x₀ + W x₀ * I) * (w * I)) x₀ := by
  obtain ⟨r, hr, P, hd, hP⟩ := exists_primitive hh
  have hball := ball_mem_nhds (x₀ + W x₀ * I : ℂ) hr
  have c1 : ContinuousAt (fun x : ℝ ↦ (x + W x * I : ℂ)) x₀ := by fun_prop
  have c2 : ContinuousAt (fun x : ℝ ↦ (x + W x₀ * I : ℂ)) x₀ := by fun_prop
  have he : (fun x : ℝ ↦ I * ∫ t in W x₀..W x, h (x + t * I)) =ᶠ[𝓝 x₀]
      fun x ↦ P (x + W x * I) - P (x + W x₀ * I) := by
    filter_upwards [c1.preimage_mem_nhds hball, c2.preimage_mem_nhds hball] with x h1 h2
    exact vertical_eq_sub hd hP h2 h1
  have hP0 := hP _ (mem_ball_self hr)
  constructor
  · refine ContinuousAt.congr ?_ he.symm
    have a1 : ContinuousAt (fun x : ℝ ↦ P (x + W x * I)) x₀ :=
      ContinuousAt.comp_of_eq hP0.continuousAt c1 rfl
    have a2 : ContinuousAt (fun x : ℝ ↦ P (x + W x₀ * I)) x₀ :=
      ContinuousAt.comp_of_eq hP0.continuousAt c2 rfl
    exact a1.sub a2
  · intro w hw
    refine HasDerivAt.congr_of_eventuallyEq ?_ he
    have h1 : HasDerivAt (fun x : ℝ ↦ (x + W x * I : ℂ)) (1 + w * I) x₀ :=
      (Complex.ofRealCLM.hasDerivAt (x := x₀)).add (hw.ofReal_comp.mul_const I)
    have h2 : HasDerivAt (fun x : ℝ ↦ (x + W x₀ * I : ℂ)) 1 x₀ :=
      (Complex.ofRealCLM.hasDerivAt (x := x₀)).add_const _
    have b1 : HasDerivAt (fun x : ℝ ↦ P (x + W x * I)) _ x₀ := hP0.scomp_of_eq x₀ h1 rfl
    have b2 : HasDerivAt (fun x : ℝ ↦ P (x + W x₀ * I)) _ x₀ := hP0.scomp_of_eq x₀ h2 rfl
    convert b1.sub b2 using 1
    simp only [smul_eq_mul]; ring

/-- Moving a fixed vertical segment sideways: Cauchy's theorem for a rectangle. -/
theorem vertical_move {x₀ α β : ℝ} (hαβ : α ≤ β)
    (hh : ∀ y ∈ Icc α β, AnalyticAt ℂ h (x₀ + y * I)) :
    HasDerivAt (fun x : ℝ ↦ I * ∫ t in α..β, h (x + t * I))
      (h (x₀ + β * I) - h (x₀ + α * I)) x₀ := by
  -- a neighborhood of the segment
  have hO : IsOpen {z : ℂ | AnalyticAt ℂ h z} := isOpen_analyticAt ℂ h
  have hO' : IsOpen ((fun p : ℝ × ℝ ↦ (p.1 + p.2 * I : ℂ)) ⁻¹' {z : ℂ | AnalyticAt ℂ h z}) :=
    hO.preimage (by fun_prop)
  obtain ⟨V, S, hV, -, hxV, hS, hVS⟩ := generalized_tube_lemma (isCompact_singleton (x := x₀))
    (isCompact_Icc (a := α) (b := β)) hO' (by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain rfl : x = _ := hx
      exact hh y hy)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV x₀ (hxV rfl)
  have han : ∀ x ∈ ball x₀ ε, ∀ y ∈ Icc α β, AnalyticAt ℂ h (x + y * I) := fun x hx y hy ↦
    hVS (show (x, y) ∈ V ×ˢ S from ⟨hεV hx, hS hy⟩)
  have hcont : ∀ y ∈ Icc α β, ContinuousOn (fun x : ℝ ↦ h (x + y * I)) (ball x₀ ε) :=
    fun y hy x hx ↦ ((han x hx y hy).continuousAt.comp (f := fun x : ℝ ↦ (x + y * I : ℂ))
      (by fun_prop)).continuousWithinAt
  have hder : ∀ y ∈ Icc α β, HasDerivAt (fun x : ℝ ↦ ∫ r in x₀..x, h (r + y * I))
      (h (x₀ + y * I)) x₀ := fun y hy ↦ by
    refine intervalIntegral.integral_hasDerivAt_right (by simp) ?_
      ((hcont y hy).continuousAt (ball_mem_nhds _ hε))
    exact (hcont y hy).stronglyMeasurableAtFilter isOpen_ball _ (mem_ball_self hε)
  have he : (fun x : ℝ ↦ I * ∫ t in α..β, h (x + t * I)) =ᶠ[𝓝 x₀] fun x ↦
      ((∫ r in x₀..x, h (r + β * I)) - ∫ r in x₀..x, h (r + α * I)) +
        I * ∫ t in α..β, h (x₀ + t * I) := by
    filter_upwards [ball_mem_nhds x₀ hε] with x hx
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h (⟨x₀, α⟩ : ℂ) ⟨x, β⟩
      fun z hz ↦ by
        have h1 : z.re ∈ ball x₀ ε := (convex_ball x₀ ε).ordConnected.uIcc_subset
          (mem_ball_self hε) hx hz.1
        have h2 : z.im ∈ Icc α β := by have := hz.2; rwa [uIcc_of_le hαβ] at this
        have := han _ h1 _ h2
        rw [Complex.re_add_im] at this
        exact this.differentiableAt.differentiableWithinAt
    simp only [smul_eq_mul] at this
    linear_combination this
  exact (((hder β ⟨hαβ, le_rfl⟩).sub (hder α ⟨le_rfl, hαβ⟩)).add_const _).congr_of_eventuallyEq he

variable {W₁ W₂ : ℝ → ℝ}

theorem slab_eventuallyEq {x₀ : ℝ} (hle : W₁ x₀ ≤ W₂ x₀)
    (hh : ∀ y ∈ Icc (W₁ x₀) (W₂ x₀), AnalyticAt ℂ h (x₀ + y * I)) (h₁ : ContinuousAt W₁ x₀)
    (h₂ : ContinuousAt W₂ x₀) : slab h W₁ W₂ =ᶠ[𝓝 x₀] fun x ↦
      (I * ∫ t in W₁ x₀..W₂ x₀, h (x + t * I)) - (I * ∫ t in W₁ x₀..W₁ x, h (x + t * I)) +
        I * ∫ t in W₂ x₀..W₂ x, h (x + t * I) := by
  have hO' : IsOpen ((fun p : ℝ × ℝ ↦ (p.1 + p.2 * I : ℂ)) ⁻¹' {z : ℂ | AnalyticAt ℂ h z}) :=
    (isOpen_analyticAt ℂ h).preimage (by fun_prop)
  obtain ⟨V, S, hV, hSo, hxV, hS, hVS⟩ := generalized_tube_lemma (isCompact_singleton (x := x₀))
    (isCompact_Icc (a := W₁ x₀) (b := W₂ x₀)) hO' (by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain rfl : x = _ := hx
      exact hh y hy)
  obtain ⟨ε₁, hε₁, hS₁⟩ := Metric.isOpen_iff.1 hSo _ (hS ⟨le_rfl, hle⟩)
  obtain ⟨ε₂, hε₂, hS₂⟩ := Metric.isOpen_iff.1 hSo _ (hS ⟨hle, le_rfl⟩)
  filter_upwards [hV.mem_nhds (hxV rfl), h₁.preimage_mem_nhds (ball_mem_nhds _ hε₁),
    h₂.preimage_mem_nhds (ball_mem_nhds _ hε₂)] with x hx h3 h4
  have key : ∀ a b : ℝ, uIcc a b ⊆ S → IntervalIntegrable (fun t : ℝ ↦ h (x + t * I)) volume a b :=
    fun a b hab ↦ ContinuousOn.intervalIntegrable fun t ht ↦
      ((show AnalyticAt ℂ h (x + t * I) from hVS (show (x, t) ∈ V ×ˢ S from
        ⟨hx, hab ht⟩)).continuousAt.comp (f := fun t : ℝ ↦ (x + t * I : ℂ))
          (by fun_prop)).continuousWithinAt
  have i1 := key (W₁ x₀) (W₂ x₀) (by rwa [uIcc_of_le hle])
  have i2 := key (W₁ x₀) (W₁ x)
    (((convex_ball _ ε₁).ordConnected.uIcc_subset (mem_ball_self hε₁) h3).trans hS₁)
  have i3 := key (W₂ x₀) (W₂ x)
    (((convex_ball _ ε₂).ordConnected.uIcc_subset (mem_ball_self hε₂) h4).trans hS₂)
  rw [slab, ← intervalIntegral.integral_add_adjacent_intervals (i2.symm.trans i1) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i2.symm i1,
    intervalIntegral.integral_symm (W₁ x₀) (W₁ x)]
  ring

theorem hasDerivAt_slab {x₀ w₁ w₂ : ℝ} (hle : W₁ x₀ ≤ W₂ x₀)
    (hh : ∀ y ∈ Icc (W₁ x₀) (W₂ x₀), AnalyticAt ℂ h (x₀ + y * I)) (h₁ : HasDerivAt W₁ w₁ x₀)
    (h₂ : HasDerivAt W₂ w₂ x₀) : HasDerivAt (slab h W₁ W₂)
      (h (x₀ + W₂ x₀ * I) * (1 + w₂ * I) - h (x₀ + W₁ x₀ * I) * (1 + w₁ * I)) x₀ := by
  refine HasDerivAt.congr_of_eventuallyEq ?_
    (slab_eventuallyEq hle hh h₁.continuousAt h₂.continuousAt)
  convert ((vertical_move hle hh).sub
    ((vertical_short (hh _ ⟨le_rfl, hle⟩) h₁.continuousAt).2 _ h₁)).add
    ((vertical_short (hh _ ⟨hle, le_rfl⟩) h₂.continuousAt).2 _ h₂) using 1
  ring

theorem continuousAt_slab {x₀ : ℝ} (hle : W₁ x₀ ≤ W₂ x₀)
    (hh : ∀ y ∈ Icc (W₁ x₀) (W₂ x₀), AnalyticAt ℂ h (x₀ + y * I)) (h₁ : ContinuousAt W₁ x₀)
    (h₂ : ContinuousAt W₂ x₀) : ContinuousAt (slab h W₁ W₂) x₀ := by
  refine ContinuousAt.congr ?_ (slab_eventuallyEq hle hh h₁ h₂).symm
  exact ((vertical_move hle hh).continuousAt.sub (vertical_short (hh _ ⟨le_rfl, hle⟩) h₁).1).add
    (vertical_short (hh _ ⟨hle, le_rfl⟩) h₂).1

end ErgodicLaplace
