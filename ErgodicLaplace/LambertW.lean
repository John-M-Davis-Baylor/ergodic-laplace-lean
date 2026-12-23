/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Mathlib

/-!
# The two real branches of the Lambert `W` function

Mathlib has no Lambert `W` function. We define the branches `W₀ : [-1/e, ∞) → [-1, ∞)` and
`W₋₁ : [-1/e, 0) → (-∞, -1]` as inverses of `w ↦ w eʷ`, for use in Example 3.2.
-/

open Set Filter Topology

namespace ErgodicLaplace

/-- `w ↦ w eʷ`. -/
noncomputable def mulExp (w : ℝ) : ℝ := w * Real.exp w

/-- The principal branch `W₀`. -/
noncomputable def lambertW₀ : ℝ → ℝ := Function.invFunOn mulExp (Ici (-1))

/-- The branch `W₋₁`. -/
noncomputable def lambertWm : ℝ → ℝ := Function.invFunOn mulExp (Iic (-1))

theorem continuous_mulExp : Continuous mulExp := continuous_id.mul Real.continuous_exp

theorem hasDerivAt_mulExp (w : ℝ) : HasDerivAt mulExp ((1 + w) * Real.exp w) w :=
  ((hasDerivAt_id w).mul (Real.hasDerivAt_exp w)).congr_deriv (by simp; ring)

theorem mulExp_neg_one : mulExp (-1) = -Real.exp (-1) := by simp [mulExp]

theorem strictMonoOn_mulExp : StrictMonoOn mulExp (Ici (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) continuous_mulExp.continuousOn fun w hw ↦ ?_
  rw [interior_Ici, mem_Ioi] at hw
  rw [(hasDerivAt_mulExp w).deriv]
  exact mul_pos (by linarith) (Real.exp_pos _)

theorem strictAntiOn_mulExp : StrictAntiOn mulExp (Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) continuous_mulExp.continuousOn fun w hw ↦ ?_
  rw [interior_Iic, mem_Iio] at hw
  rw [(hasDerivAt_mulExp w).deriv]
  exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)

theorem lambertW₀_spec {y : ℝ} (hy : -Real.exp (-1) ≤ y) :
    -1 ≤ lambertW₀ y ∧ mulExp (lambertW₀ y) = y := by
  have h : ∃ w ∈ Ici (-1 : ℝ), mulExp w = y := by
    have h1 : (-1 : ℝ) ≤ max y 0 := le_max_of_le_right (by norm_num)
    have h2 : y ≤ mulExp (max y 0) := by
      have h3 : 1 ≤ Real.exp (max y 0) := Real.one_le_exp (le_max_right _ _)
      have h4 : (0 : ℝ) ≤ max y 0 := le_max_right _ _
      unfold mulExp
      nlinarith [le_max_left y 0]
    obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc h1 continuous_mulExp.continuousOn
      ⟨by rwa [mulExp_neg_one], h2⟩
    exact ⟨w, hw.1, rfl⟩
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

theorem lambertWm_spec {y : ℝ} (hy : -Real.exp (-1) ≤ y) (hy0 : y < 0) :
    lambertWm y ≤ -1 ∧ mulExp (lambertWm y) = y := by
  have h : ∃ w ∈ Iic (-1 : ℝ), mulExp w = y := by
    have h1 : Tendsto mulExp atBot (𝓝 0) := by
      have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_neg_atBot_atTop
      have h3 := h2.neg
      rw [neg_zero] at h3
      refine h3.congr fun w ↦ ?_
      simp [mulExp]
    obtain ⟨w₀, h2, h3⟩ := ((h1.eventually_const_lt hy0).and (eventually_le_atBot (-1))).exists
    obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc' h3 continuous_mulExp.continuousOn
      ⟨by rwa [mulExp_neg_one], h2.le⟩
    exact ⟨w, hw.2, rfl⟩
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

theorem lt_lambertW₀_iff {y w : ℝ} (hy : -Real.exp (-1) ≤ y) (hw : -1 ≤ w) :
    w < lambertW₀ y ↔ mulExp w < y := by
  obtain ⟨h1, h2⟩ := lambertW₀_spec hy
  rw [← strictMonoOn_mulExp.lt_iff_lt hw h1, h2]

theorem lambertW₀_lt_iff {y w : ℝ} (hy : -Real.exp (-1) ≤ y) (hw : -1 ≤ w) :
    lambertW₀ y < w ↔ y < mulExp w := by
  obtain ⟨h1, h2⟩ := lambertW₀_spec hy
  rw [← strictMonoOn_mulExp.lt_iff_lt h1 hw, h2]

/-- The real solutions of `w eʷ = y` for `-1/e ≤ y < 0`. -/
theorem mulExp_eq_iff {y w : ℝ} (hy : -Real.exp (-1) ≤ y) (hy0 : y < 0) :
    mulExp w = y ↔ w = lambertW₀ y ∨ w = lambertWm y := by
  obtain ⟨h1, h2⟩ := lambertW₀_spec hy
  obtain ⟨h3, h4⟩ := lambertWm_spec hy hy0
  constructor
  · intro h
    rcases le_total (-1) w with h5 | h5
    · exact Or.inl (strictMonoOn_mulExp.injOn h5 h1 (h.trans h2.symm))
    · exact Or.inr (strictAntiOn_mulExp.injOn h5 h3 (h.trans h4.symm))
  · rintro (rfl | rfl) <;> assumption

/-- `W₀(1/e)` lies between `0` and `1`. -/
theorem lambertW₀_inv_exp : 0 < lambertW₀ (Real.exp (-1)) ∧ lambertW₀ (Real.exp (-1)) < 1 := by
  have h : -Real.exp (-1) ≤ Real.exp (-1) := by linarith [Real.exp_pos (-1)]
  rw [lt_lambertW₀_iff h (by norm_num), lambertW₀_lt_iff h (by norm_num)]
  constructor
  · simp [mulExp, Real.exp_pos]
  · rw [mulExp, one_mul]; exact Real.exp_lt_exp.2 (by norm_num)

end ErgodicLaplace
