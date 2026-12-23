/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Morse
import ErgodicLaplace.Periodic

/-!
# Example 3.1: `T = {0, α, α + δ, 2α + δ, 2α + 2δ, …}`

## Main statements

* `example_3_1_region`: the region is `(1 + cα)(1 + cδ) < |1 + αz| |1 + δz|`.
* `example_3_1_saddle`: the only saddle is `x = -(α + δ)/(2αδ)`; the paper prints `-(α + δ)/(αδ)`.
* `example_3_1_level`: it is at the critical level iff `16δ²α²(1 + cδ)²(1 + cα)² = (δ - α)⁴`.
* `example_3_1_solutions`: the positive solutions `δ` are `δ₁`, and `δ₂` if `αc < (√2 - 1)/2`.
* `example_3_1_components`: the complement of the region has two components if `δ < δ₁`, or if
  `αc < (√2 - 1)/2` and `δ > δ₂`, and one component otherwise. So there are two disconnections for
  `α` sufficiently *small*, not large.
* `example_3_1_numbers`: the values for `α = 1/2`, `c = 1/4`.
-/

open Set Filter Topology

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW

variable {α δ c : ℝ}

/-- The two graininesses. -/
def val1 (α δ : ℝ) : Fin 2 → ℝ × Bool := ![(α, false), (δ, false)]

/-- `T = {0, α, α + δ, 2α + δ, 2α + 2δ, …}`. -/
noncomputable def T1 (hα : 0 < α) (hδ : 0 < δ) : GrainSeq :=
  GrainSeq.ofLabels ![α, δ] (fun k ↦ by fin_cases k <;> simpa) alt

theorem cnt_alt (k : Fin 2) : cnt alt 2 k = 1 := by
  fin_cases k <;> rfl

/-- **Example 3.1**, the region of convergence. -/
theorem example_3_1_region (hα : 0 < α) (hδ : 0 < δ) (hc : 0 ≤ c) :
    convRegion (T1 hα hδ).T c =
      {z | (1 + c * α) * (1 + c * δ) < ‖1 + (α : ℂ) * z‖ * ‖1 + (δ : ℂ) * z‖} := by
  rw [periodic_region (m := val1 α δ) (isT0_grainSeq _) (T1 hα hδ).D (grainSeq_zero _) (l := alt)
    (fun n ↦ ?_) (fun k ↦ by fin_cases k <;> simpa [val1]) two_pos alt_period cnt_alt
    (fun _ ↦ one_pos) hc]
  · have h1 : ∀ a : ℝ, 0 < a → ‖(1 : ℂ) + (a : ℂ) * c‖ = 1 + c * a := fun a ha ↦ by
      have : (1 : ℂ) + (a : ℂ) * c = ((1 + c * a : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ext z
    simp only [component, mem_ofPred_eq, growth, Finset.sum_filter, Finset.prod_filter,
      Fin.sum_univ_two, Fin.prod_univ_two]
    simp [val1, h1 α hα, h1 δ hδ]
  · rw [GrainSeq.D_g]
    by_cases h : n % 2 = 0 <;> simp [T1, GrainSeq.ofLabels, alt, val1, h]

/-! ### The saddle and its level -/

theorem profile_two (α δ x y : ℝ) : profile ![α, δ] 0 (fun _ ↦ 1) x y =
    ((1 + α * x) ^ 2 + (α * y) ^ 2) * ((1 + δ * x) ^ 2 + (δ * y) ^ 2) := by
  simp [profile, Fin.prod_univ_two]

/-- **The saddle of Example 3.1**, corrected: `x = -(α + δ)/(2αδ)`. For `α = δ` there is none. -/
theorem example_3_1_saddle (hα : 0 < α) (hδ : 0 < δ) (x : ℝ) :
    (RegAt ![α, δ] x 0 ∧ α / (1 + α * x) + δ / (1 + δ * x) = 0) ↔
      α ≠ δ ∧ x = -(α + δ) / (2 * α * δ) := by
  have hreg : RegAt ![α, δ] x 0 ↔ 1 + α * x ≠ 0 ∧ 1 + δ * x ≠ 0 := by
    rw [regAt_real, Fin.forall_fin_two]; rfl
  rw [hreg]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [div_add_div _ _ h1 h2, div_eq_zero_iff, or_iff_left (mul_ne_zero h1 h2)] at h3
    have h4 : x = -(α + δ) / (2 * α * δ) := by
      rw [eq_div_iff (by positivity)]; linarith
    refine ⟨?_, h4⟩
    rintro rfl
    refine h1 ?_
    rw [h4]; field_simp; ring
  · rintro ⟨hne, rfl⟩
    have e1 : 1 + α * (-(α + δ) / (2 * α * δ)) = (δ - α) / (2 * δ) := by field_simp; ring
    have e2 : 1 + δ * (-(α + δ) / (2 * α * δ)) = (α - δ) / (2 * α) := by field_simp; ring
    have h1 : δ - α ≠ 0 := sub_ne_zero.2 hne.symm
    have h2 : α - δ ≠ 0 := sub_ne_zero.2 hne
    rw [e1, e2]
    refine ⟨⟨by positivity, by positivity⟩, ?_⟩
    rw [← neg_sub δ α]
    field_simp; ring

theorem profile_saddle (hα : 0 < α) (hδ : 0 < δ) :
    profile ![α, δ] 0 (fun _ ↦ 1) (-(α + δ) / (2 * α * δ)) 0 =
      ((δ - α) ^ 2 / (4 * α * δ)) ^ 2 := by
  rw [profile_two]; field_simp; ring

/-- **The level surface of Example 3.1** (Fig. 2). -/
theorem example_3_1_level (hα : 0 < α) (hδ : 0 < δ) :
    profile ![α, δ] 0 (fun _ ↦ 1) (-(α + δ) / (2 * α * δ)) 0 =
        profile ![α, δ] 0 (fun _ ↦ 1) c 0 ↔
      16 * δ ^ 2 * α ^ 2 * (1 + c * δ) ^ 2 * (1 + c * α) ^ 2 = (δ - α) ^ 4 := by
  rw [profile_saddle hα hδ, profile_two, div_pow, div_eq_iff (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem level_lt_iff (hα : 0 < α) (hδ : 0 < δ) (hc : 0 ≤ c) :
    profile ![α, δ] 0 (fun _ ↦ 1) c 0 <
        profile ![α, δ] 0 (fun _ ↦ 1) (-(α + δ) / (2 * α * δ)) 0 ↔
      4 * α * δ * ((1 + c * α) * (1 + c * δ)) < (δ - α) ^ 2 := by
  have h1 : profile ![α, δ] 0 (fun _ ↦ 1) c 0 = ((1 + c * α) * (1 + c * δ)) ^ 2 := by
    rw [profile_two]; ring
  rw [profile_saddle hα hδ, h1, sq_lt_sq₀ (by positivity) (by positivity),
    lt_div_iff₀ (by positivity), mul_comm]

/-- The complement of the region has two components iff `4αδ(1 + cα)(1 + cδ) < (δ - α)²`. -/
theorem example_3_1_holes (hα : 0 < α) (hδ : 0 < δ) (hc : 0 ≤ c) :
    Nat.card (ConnectedComponents ((convRegion (T1 hα hδ).T c)ᶜ : Set ℂ)) =
      if 4 * α * δ * ((1 + c * α) * (1 + c * δ)) < (δ - α) ^ 2 then 2 else 1 := by
  have hm : ∀ i, 0 < ![α, δ] i := fun i ↦ by fin_cases i <;> simpa
  have h1 : (convRegion (T1 hα hδ).T c)ᶜ = {z : ℂ | profile ![α, δ] 0 (fun _ ↦ 1) z.re z.im ≤
      profile ![α, δ] 0 (fun _ ↦ 1) c 0} := by
    ext z
    rw [example_3_1_region hα hδ hc, mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, not_lt,
      profile_two, profile_two, ← norm_sq_factor, ← norm_sq_factor, ← mul_pow]
    rw [show ((1 + α * c) ^ 2 + (α * 0) ^ 2) * ((1 + δ * c) ^ 2 + (δ * 0) ^ 2) =
      ((1 + c * α) * (1 + c * δ)) ^ 2 by ring, sq_le_sq₀ (by positivity) (by positivity)]
  have hslope : ∀ x, ErgodicPSW.slope ![α, δ] 0 (fun _ ↦ 1) x = 0 ↔
      α / (1 + α * x) + δ / (1 + δ * x) = 0 := fun x ↦ by
    simp [ErgodicPSW.slope, Fin.sum_univ_two]
  rw [h1, card_holes hm (fun _ ↦ one_pos) le_rfl hc]
  split_ifs with h
  · have hne : α ≠ δ := by
      rintro rfl
      have : 0 < 4 * α * α * ((1 + c * α) * (1 + c * α)) := by positivity
      simp at h; linarith
    have : saddlesAbove ![α, δ] 0 (fun _ ↦ 1) c = {-(α + δ) / (2 * α * δ)} := by
      ext x
      rw [saddlesAbove, mem_ofPred_eq, mem_singleton_iff, hslope, ← and_assoc,
        example_3_1_saddle hα hδ]
      constructor
      · rintro ⟨⟨-, h⟩, -⟩; exact h
      · rintro rfl; exact ⟨⟨hne, rfl⟩, (level_lt_iff hα hδ hc).2 h⟩
    rw [this, Set.ncard_singleton]
  · have : saddlesAbove ![α, δ] 0 (fun _ ↦ 1) c = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      rw [saddlesAbove, mem_ofPred_eq, hslope, ← and_assoc, example_3_1_saddle hα hδ] at hx
      obtain ⟨⟨-, rfl⟩, h2⟩ := hx
      exact h ((level_lt_iff hα hδ hc).1 h2)
    rw [this, Set.ncard_empty]

/-! ### The two values `δ₁`, `δ₂` -/

/-- `δ₁` in the last form given in the paper. -/
noncomputable def delta1 (α c : ℝ) : ℝ :=
  (√2 - 1) / 2 * (1 / (α * c + (√2 + 1) / 2)) * α

/-- `δ₂` as in the paper. -/
noncomputable def delta2 (α c : ℝ) : ℝ :=
  -((2 * √2 * (α * c) + 2 * (α * c) + 2 * √2 + 3) / (4 * α ^ 2 * c ^ 2 + 4 * (α * c) - 1)) * α

theorem sqrt_two_facts : √2 ^ 2 = 2 ∧ 1 < √2 ∧ √2 < 3 / 2 := by
  refine ⟨Real.sq_sqrt (by norm_num), ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The first form of `δ₁` in the paper. It is valid if `αc ≠ (√2 - 1)/2`; the last form is valid
without this condition, and `δ₁` solves the equation also if `αc = (√2 - 1)/2`. -/
theorem delta1_eq (hα : 0 < α) (hc : 0 ≤ c) (h : α * c ≠ (√2 - 1) / 2) : delta1 α c =
    (2 * √2 * (α * c) - 2 * (α * c) + 2 * √2 - 3) / (4 * c ^ 2 * α ^ 2 + 4 * (α * c) - 1) * α := by
  obtain ⟨h1, h2, -⟩ := sqrt_two_facts
  have ha : 0 ≤ α * c := mul_nonneg hα.le hc
  have h3 : 4 * c ^ 2 * α ^ 2 + 4 * (α * c) - 1 =
      4 * ((α * c - (√2 - 1) / 2) * (α * c + (√2 + 1) / 2)) := by nlinarith
  have h4 : α * c - (√2 - 1) / 2 ≠ 0 := sub_ne_zero.2 h
  have h5 : α * c + (√2 + 1) / 2 ≠ 0 := by positivity
  have h6 : 2 * √2 * (α * c) - 2 * (α * c) + 2 * √2 - 3 =
      2 * (√2 - 1) * (α * c - (√2 - 1) / 2) := by nlinarith
  rw [h3, h6, delta1]
  congr 1
  rw [eq_div_iff (mul_ne_zero four_ne_zero (mul_ne_zero h4 h5)), mul_one_div, div_mul_eq_mul_div,
    div_eq_iff h5]
  ring

/-- `uₚ = 3 + 2a + 2√2(1 + a)` and `uₘ = 3 + 2a - 2√2(1 + a)`: the solutions of the level equation
are `α / u`. -/
theorem delta1_mul (hα : 0 < α) (hc : 0 ≤ c) :
    0 < 3 + 2 * (α * c) + 2 * √2 * (1 + α * c) ∧
      delta1 α c = α / (3 + 2 * (α * c) + 2 * √2 * (1 + α * c)) := by
  obtain ⟨h1, h2, -⟩ := sqrt_two_facts
  have ha : 0 ≤ α * c := mul_nonneg hα.le hc
  have h3 : 0 < 3 + 2 * (α * c) + 2 * √2 * (1 + α * c) := by positivity
  refine ⟨h3, ?_⟩
  have h5 : 0 < α * c + (√2 + 1) / 2 := by positivity
  rw [delta1, eq_div_iff h3.ne', mul_one_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_iff h5.ne']
  linear_combination (α * (1 + α * c)) * h1

theorem uₘ_pos_iff : 0 < 3 + 2 * (α * c) - 2 * √2 * (1 + α * c) ↔ α * c < (√2 - 1) / 2 := by
  obtain ⟨h1, h2, -⟩ := sqrt_two_facts
  have h3 : 3 + 2 * (α * c) - 2 * √2 * (1 + α * c) = (√2 - 1) * (√2 - 1 - 2 * (α * c)) := by
    nlinarith
  rw [h3, mul_pos_iff_of_pos_left (by linarith)]
  constructor <;> intro h <;> linarith

theorem delta2_mul (hα : 0 < α) (hc : 0 ≤ c) (h : α * c < (√2 - 1) / 2) :
    delta2 α c = α / (3 + 2 * (α * c) - 2 * √2 * (1 + α * c)) := by
  obtain ⟨h1, h2, -⟩ := sqrt_two_facts
  have h3 := (delta1_mul hα hc).1
  have h4 := uₘ_pos_iff.2 h
  have h5 : 4 * α ^ 2 * c ^ 2 + 4 * (α * c) - 1 =
      -((3 + 2 * (α * c) + 2 * √2 * (1 + α * c)) * (3 + 2 * (α * c) - 2 * √2 * (1 + α * c))) := by
    linear_combination (-4 * (1 + α * c) ^ 2) * h1
  rw [delta2, h5, div_neg, neg_neg, eq_div_iff h4.ne', div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_iff (mul_pos h3 h4).ne']
  ring

/-- `δ₁` is always positive. -/
theorem delta1_pos (hα : 0 < α) (hc : 0 ≤ c) : 0 < delta1 α c := by
  obtain ⟨h1, h2⟩ := delta1_mul hα hc
  rw [h2]; positivity

/-- `δ₂` is positive below the hyperbola `αc = (√2 - 1)/2` (Fig. 3), and `δ₁ < α < δ₂` there. -/
theorem delta2_gt (hα : 0 < α) (hc : 0 ≤ c) (h : α * c < (√2 - 1) / 2) :
    delta1 α c < α ∧ α < delta2 α c := by
  obtain ⟨h1, h2, h3⟩ := sqrt_two_facts
  have ha : 0 ≤ α * c := mul_nonneg hα.le hc
  obtain ⟨h4, h5⟩ := delta1_mul hα hc
  rw [h5, delta2_mul hα hc h, div_lt_iff₀ h4, lt_div_iff₀ (uₘ_pos_iff.2 h)]
  constructor <;> nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ √2 - 1), mul_pos hα (by
    linarith : (0 : ℝ) < √2 - 1), mul_nonneg hα.le ha, mul_nonneg (mul_nonneg hα.le ha)
    (by linarith : (0 : ℝ) ≤ √2 - 1)]

/-- On and above the hyperbola, `δ₂` is not positive. (For `αc = (√2 - 1)/2` its denominator
vanishes, and Lean's convention gives `δ₂ = 0`.) -/
theorem delta2_nonpos (hα : 0 < α) (hc : 0 ≤ c) (h : (√2 - 1) / 2 ≤ α * c) :
    delta2 α c ≤ 0 := by
  obtain ⟨h1, h2, -⟩ := sqrt_two_facts
  have ha : 0 ≤ α * c := mul_nonneg hα.le hc
  have h5 : 0 ≤ 4 * α ^ 2 * c ^ 2 + 4 * (α * c) - 1 := by nlinarith
  rw [delta2, neg_mul, neg_nonpos]
  positivity

theorem level_factor (α δ c : ℝ) : (δ - α) ^ 2 - 4 * α * δ * ((1 + c * α) * (1 + c * δ)) =
    (α - (3 + 2 * (α * c) + 2 * √2 * (1 + α * c)) * δ) *
      (α - (3 + 2 * (α * c) - 2 * √2 * (1 + α * c)) * δ) := by
  obtain ⟨h1, -, -⟩ := sqrt_two_facts
  linear_combination (4 * (1 + α * c) ^ 2 * δ ^ 2) * h1

/-- **Example 3.1**: the complement of the region is disconnected exactly for `δ < δ₁`, and for
`δ > δ₂` if `αc < (√2 - 1)/2`. -/
theorem disconnected_iff (hα : 0 < α) (hδ : 0 < δ) (hc : 0 ≤ c) :
    4 * α * δ * ((1 + c * α) * (1 + c * δ)) < (δ - α) ^ 2 ↔
      δ < delta1 α c ∨ (α * c < (√2 - 1) / 2 ∧ delta2 α c < δ) := by
  obtain ⟨h1, h2, -⟩ := sqrt_two_facts
  have ha : 0 ≤ α * c := mul_nonneg hα.le hc
  obtain ⟨h4, h5⟩ := delta1_mul hα hc
  have hle : α - (3 + 2 * (α * c) + 2 * √2 * (1 + α * c)) * δ <
      α - (3 + 2 * (α * c) - 2 * √2 * (1 + α * c)) * δ := by
    have : 0 < √2 * (1 + α * c) * δ := by positivity
    nlinarith
  rw [← sub_pos, level_factor, mul_pos_iff, h5, lt_div_iff₀ h4]
  refine or_congr ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by linarith⟩⟩ ?_
  constructor
  · rintro ⟨-, h⟩
    have h6 : α * c < (√2 - 1) / 2 := by
      rw [← uₘ_pos_iff]
      by_contra h7
      nlinarith
    refine ⟨h6, ?_⟩
    rw [delta2_mul hα hc h6, div_lt_iff₀ (uₘ_pos_iff.2 h6)]; linarith
  · rintro ⟨h6, h7⟩
    rw [delta2_mul hα hc h6, div_lt_iff₀ (uₘ_pos_iff.2 h6)] at h7
    constructor <;> linarith

/-- **Example 3.1, the number of components of the complement**: two for `0 < δ < δ₁`; one for
`δ₁ ≤ δ`, as long as `δ ≤ δ₂` if `αc < (√2 - 1)/2`; two again for `δ > δ₂` in that case. -/
theorem example_3_1_components (hα : 0 < α) (hδ : 0 < δ) (hc : 0 ≤ c) :
    Nat.card (ConnectedComponents ((convRegion (T1 hα hδ).T c)ᶜ : Set ℂ)) =
      if δ < delta1 α c ∨ (α * c < (√2 - 1) / 2 ∧ delta2 α c < δ) then 2 else 1 := by
  rw [example_3_1_holes hα hδ hc]
  simp only [disconnected_iff hα hδ hc]

/-- **The solutions of the level equation** with `δ > 0`: always `δ₁`, and `δ₂` exactly if
`αc < (√2 - 1)/2`. -/
theorem example_3_1_solutions (hα : 0 < α) (hδ : 0 < δ) (hc : 0 ≤ c) :
    16 * δ ^ 2 * α ^ 2 * (1 + c * δ) ^ 2 * (1 + c * α) ^ 2 = (δ - α) ^ 4 ↔
      δ = delta1 α c ∨ (α * c < (√2 - 1) / 2 ∧ δ = delta2 α c) := by
  obtain ⟨h4, h5⟩ := delta1_mul hα hc
  have h1 : 16 * δ ^ 2 * α ^ 2 * (1 + c * δ) ^ 2 * (1 + c * α) ^ 2 = (δ - α) ^ 4 ↔
      (δ - α) ^ 2 - 4 * α * δ * ((1 + c * α) * (1 + c * δ)) = 0 := by
    have h2 : 0 < (δ - α) ^ 2 + 4 * α * δ * ((1 + c * α) * (1 + c * δ)) := by positivity
    rw [← mul_eq_zero_iff_left h2.ne']
    constructor <;> intro h <;> linarith
  rw [h1, level_factor, mul_eq_zero, h5, eq_div_iff h4.ne']
  refine or_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ ?_
  constructor
  · intro h
    have h6 : α * c < (√2 - 1) / 2 := by
      rw [← uₘ_pos_iff]
      by_contra h7
      nlinarith
    exact ⟨h6, by rw [delta2_mul hα hc h6, eq_div_iff (uₘ_pos_iff.2 h6).ne']; linarith⟩
  · rintro ⟨h6, h7⟩
    rw [delta2_mul hα hc h6, eq_div_iff (uₘ_pos_iff.2 h6).ne'] at h7
    linarith

/-- **The numbers of Example 3.1** for `α = 1/2`, `c = 1/4`. -/
theorem example_3_1_numbers :
    delta1 (1 / 2) (1 / 4) = (26 - 18 * √2) / 7 ∧ delta2 (1 / 2) (1 / 4) = (26 + 18 * √2) / 7 ∧
    |delta1 (1 / 2) (1 / 4) - 0.0777| < 0.0001 ∧ |delta2 (1 / 2) (1 / 4) - 7.3508| < 0.0001 ∧
    -(1 / 2 + delta1 (1 / 2) (1 / 4)) / (2 * (1 / 2) * delta1 (1 / 2) (1 / 4)) =
      (36 * √2 - 59) / (-36 * √2 + 52) ∧
    -(1 / 2 + delta2 (1 / 2) (1 / 4)) / (2 * (1 / 2) * delta2 (1 / 2) (1 / 4)) =
      (36 * √2 + 59) / (-36 * √2 - 52) := by
  obtain ⟨h1, -, -⟩ := sqrt_two_facts
  have h2 : 1.41421356 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 : √2 < 1.41421357 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have e1 : delta1 (1 / 2) (1 / 4) = (26 - 18 * √2) / 7 := by
    have : (0 : ℝ) < 1 / 2 * (1 / 4) + (√2 + 1) / 2 := by positivity
    rw [delta1, div_mul_div_comm, mul_one, div_mul_eq_mul_div, div_eq_div_iff (by positivity)
      (by norm_num)]
    nlinarith
  have e2 : delta2 (1 / 2) (1 / 4) = (26 + 18 * √2) / 7 := by rw [delta2]; norm_num; ring
  rw [e1, e2]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num at h2 h3 ⊢ <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at h2 h3 ⊢ <;> linarith
  · rw [div_eq_div_iff (by norm_num at h2 h3 ⊢; intro h; linarith)
      (by norm_num at h2 h3 ⊢; intro h; linarith)]
    nlinarith
  · rw [div_eq_div_iff (by positivity) (by norm_num at h2 h3 ⊢; intro h; linarith)]
    nlinarith

end ErgodicLaplace
