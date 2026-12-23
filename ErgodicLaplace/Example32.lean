/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Morse
import ErgodicLaplace.Periodic
import ErgodicLaplace.LambertW

/-!
# Example 3.2: `T₁ = P_{a,b}` and `T₂` with the periods `a*, b` and `a*, b, b`

## Main statements

* `example_3_2_region₁`, `example_3_2_region₂`: the two regions.
* `example_3_2_disconnects₁`, `example_3_2_disconnects₂`: for `c ≥ 0`, the complement of the region
  is disconnected iff `a < k b W₀(1/e)` and `c < (-a + k b W₀(1/e))/(ab)`, for `k = 1, 2`.
* `example_3_2_R`: `R₁` and `R₂` are positive in this case, and `-(R₁ + 2/b)`, `-(R₂ + 2/b)` are
  the two real boundary points to the left of `-1/b`.
-/

open Set Filter Topology

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW

variable {a b c : ℝ}

/-- The labels `0, 1, 1, 0, 1, 1, …`. -/
def alt3 (n : ℕ) : Fin 2 := if n % 3 = 0 then 0 else 1

/-- The sequence `a*, b, b, a*, b, b, …` of `T₂`. -/
noncomputable def T2 (ha : 0 < a) (hb : 0 < b) : GrainSeq where
  s n := if n % 3 = 0 then a else b
  star n := decide (n % 3 = 0)
  pos n := by split_ifs <;> assumption
  tendsto := tendsto_sum_of_le (lt_min ha hb) fun n ↦ by
    split_ifs; exacts [min_le_left _ _, min_le_right _ _]
  maximal n h := by simp at h ⊢; omega

theorem norm_one_add_ofReal {b c : ℝ} (h : 0 ≤ 1 + b * c) :
    ‖(1 : ℂ) + (b : ℂ) * c‖ = 1 + b * c := by
  have : (1 : ℂ) + (b : ℂ) * c = ((1 + b * c : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_of_nonneg h]

/-- The region (3.2) for one interval length and one graininess with weight `k`. -/
def region2 (a b : ℝ) (k : ℕ) (c : ℝ) : Set ℂ :=
  {z | Real.exp (a * c) * (1 + b * c) ^ k < Real.exp (a * z.re) * ‖1 + (b : ℂ) * z‖ ^ k}

theorem component_two (hb : 0 < b) (hc : 0 ≤ c) (k : ℕ) :
    component ![(a, true), (b, false)] (fun i ↦ ((![1, k] i : ℕ) : ℝ)) c = region2 a b k c := by
  ext z
  simp only [component, region2, mem_ofPred_eq, growth, Finset.sum_filter, Finset.prod_filter,
    Fin.sum_univ_two, Fin.prod_univ_two]
  simp [norm_one_add_ofReal (show 0 ≤ 1 + b * c by positivity)]

/-- **Example 3.2**, the region of convergence for `T₁ = P_{a,b}`. -/
theorem example_3_2_region₁ (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    convRegion (pab a b ha hb).T c = region2 a b 1 c := by
  rw [← component_two hb hc, periodic_region (m := ![(a, true), (b, false)]) (isT0_grainSeq _)
    (pab a b ha hb).D (grainSeq_zero _) (l := alt) (fun n ↦ ?_)
    (fun k ↦ by fin_cases k <;> simpa) two_pos alt_period
    (fun k ↦ by fin_cases k <;> rfl : ∀ k, cnt alt 2 k = ![1, 1] k)
    (fun k ↦ by fin_cases k <;> simp) hc]
  rw [GrainSeq.D_g]; by_cases h : n % 2 = 0 <;> simp [pab, alt, h]

/-- **Example 3.2**, the region of convergence for `T₂`. -/
theorem example_3_2_region₂ (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    convRegion (T2 ha hb).T c = region2 a b 2 c := by
  rw [← component_two hb hc, periodic_region (m := ![(a, true), (b, false)]) (isT0_grainSeq _)
    (T2 ha hb).D (grainSeq_zero _) (l := alt3) (fun n ↦ ?_)
    (fun k ↦ by fin_cases k <;> simpa) three_pos (fun i ↦ by simp [alt3])
    (fun k ↦ by fin_cases k <;> rfl : ∀ k, cnt alt3 3 k = ![1, 2] k)
    (fun k ↦ by fin_cases k <;> simp) hc]
  rw [GrainSeq.D_g]; by_cases h : n % 3 = 0 <;> simp [T2, alt3, h]

/-! ### The saddle -/

theorem profile_unit (a b : ℝ) (k : ℕ) (x y : ℝ) :
    profile (fun _ : Unit ↦ b) (2 * a) (fun _ ↦ (k : ℝ)) x y =
      Real.exp (2 * a * x) * ((1 + b * x) ^ 2 + (b * y) ^ 2) ^ k := by
  simp [profile]

theorem saddle_unit (ha : 0 < a) (hb : 0 < b) {k : ℕ} (hk : 0 < k) (x : ℝ) :
    (RegAt (fun _ : Unit ↦ b) x 0 ∧
      ErgodicPSW.slope (fun _ : Unit ↦ b) (2 * a) (fun _ ↦ (k : ℝ)) x = 0) ↔
      1 + b * x = -(k * b / a) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [regAt_real]
  simp only [ErgodicPSW.slope, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
    one_smul, forall_const]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : b * k / (1 + b * x) = -a := by linarith
    rw [div_eq_iff h1] at h3
    field_simp; linarith
  · intro h
    rw [h]
    refine ⟨by have : 0 < k * b / a := by positivity
               linarith, ?_⟩
    field_simp; ring

/-- The complement of `region2 a b k c` has two components if
`(a/(kb)) (1 + bc) < W₀(1/e)`, and one otherwise. -/
theorem region2_holes (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) {k : ℕ} (hk : 0 < k) :
    Nat.card (ConnectedComponents ((region2 a b k c)ᶜ : Set ℂ)) =
      if a / (k * b) * (1 + b * c) < lambertW₀ (Real.exp (-1)) then 2 else 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hbc : 0 < 1 + b * c := by positivity
  have hsq : ∀ z : ℂ, (Real.exp (a * z.re) * ‖1 + (b : ℂ) * z‖ ^ k) ^ 2 =
      profile (fun _ : Unit ↦ b) (2 * a) (fun _ ↦ (k : ℝ)) z.re z.im := fun z ↦ by
    rw [profile_unit, ← norm_sq_factor, mul_pow, ← Real.exp_nat_mul, ← pow_mul, ← pow_mul,
      mul_comm k 2]
    congr 2; push_cast; ring
  have hsq' : (Real.exp (a * c) * (1 + b * c) ^ k) ^ 2 =
      profile (fun _ : Unit ↦ b) (2 * a) (fun _ ↦ (k : ℝ)) c 0 := by
    rw [profile_unit, mul_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm k 2, pow_mul]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; ring
  have h1 : (region2 a b k c)ᶜ =
      {z : ℂ | profile (fun _ : Unit ↦ b) (2 * a) (fun _ ↦ (k : ℝ)) z.re z.im ≤
        profile (fun _ : Unit ↦ b) (2 * a) (fun _ ↦ (k : ℝ)) c 0} := by
    ext z
    rw [region2, mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, not_lt, ← hsq, ← hsq',
      sq_le_sq₀ (by positivity) (by positivity)]
  set x₀ := (-(k * b / a) - 1) / b with hx₀
  have hx0 : 1 + b * x₀ = -(k * b / a) := by rw [hx₀]; field_simp; ring
  set v := a / (k * b) * (1 + b * c)
  have hv : 0 < v := by positivity
  have hlevel : profile (fun _ : Unit ↦ b) (2 * a) (fun _ ↦ (k : ℝ)) c 0 <
      profile (fun _ : Unit ↦ b) (2 * a) (fun _ ↦ (k : ℝ)) x₀ 0 ↔
      v < lambertW₀ (Real.exp (-1)) := by
    have hw : 0 < k * b / a := by positivity
    rw [lt_lambertW₀_iff (by linarith [Real.exp_pos (-1)]) (by linarith), profile_unit,
      profile_unit, hx0, mul_zero, zero_pow two_ne_zero, add_zero, add_zero, neg_sq,
      ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul (Real.exp_pos _).ne'
      (by positivity), Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_exp, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, mulExp,
      ← Real.log_lt_log_iff (by positivity) (Real.exp_pos _), Real.log_mul hv.ne'
      (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    have e1 : Real.log v = Real.log (1 + b * c) - Real.log (k * b / a) := by
      rw [← Real.log_div hbc.ne' hw.ne']; congr 1; simp only [v]; field_simp
    have e2 : a * x₀ = k * (-1 - a / (k * b)) := by rw [hx₀]; field_simp
    have e3 : a * c = k * (v - a / (k * b)) := by simp only [v]; field_simp; ring
    rw [e1, mul_assoc 2 a c, mul_assoc 2 a x₀, e2, e3]
    push_cast
    constructor
    · intro h
      have : k * (v + Real.log (1 + b * c) - Real.log (k * b / a)) < k * (-1) := by linarith
      have := lt_of_mul_lt_mul_left this hk'.le
      linarith
    · intro h
      have : k * (v + Real.log (1 + b * c) - Real.log (k * b / a)) < k * (-1) :=
        mul_lt_mul_of_pos_left (by linarith) hk'
      linarith
  have hx : ∀ x, 1 + b * x = -(k * b / a) ↔ x = x₀ := fun x ↦ by
    rw [← hx0]
    exact ⟨fun h ↦ mul_left_cancel₀ hb.ne' (by linarith), fun h ↦ by rw [h]⟩
  rw [h1, card_holes (fun _ ↦ hb) (fun _ ↦ hk') (by positivity) hc]
  split_ifs with h
  · have : saddlesAbove (fun _ : Unit ↦ b) (2 * a) (fun _ ↦ (k : ℝ)) c = {x₀} := by
      ext x
      rw [saddlesAbove, mem_ofPred_eq, mem_singleton_iff, ← and_assoc, saddle_unit ha hb hk, hx]
      constructor
      · rintro ⟨h, -⟩; exact h
      · rintro rfl; exact ⟨rfl, hlevel.2 h⟩
    rw [this, Set.ncard_singleton]
  · have : saddlesAbove (fun _ : Unit ↦ b) (2 * a) (fun _ ↦ (k : ℝ)) c = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx' ↦ ?_
      rw [saddlesAbove, mem_ofPred_eq, ← and_assoc, saddle_unit ha hb hk, hx] at hx'
      obtain ⟨rfl, h2⟩ := hx'
      exact h (hlevel.1 h2)
    rw [this, Set.ncard_empty]

/-- The form of the condition in the paper. -/
theorem condition_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) {k : ℝ} (hk : 0 < k) (W : ℝ) :
    a / (k * b) * (1 + b * c) < W ↔ a < k * b * W ∧ c < (-a + k * b * W) / (a * b) := by
  have h1 : a / (k * b) * (1 + b * c) < W ↔ a + a * b * c < k * b * W := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [h1, lt_div_iff₀ (by positivity)]
  have : 0 ≤ a * b * c := by positivity
  constructor
  · intro h; constructor <;> linarith
  · rintro ⟨-, h⟩; linarith

/-- **Example 3.2 for `T₁`**: the complement of the region of convergence is disconnected, with two
components, iff `a < b W₀(1/e)` and `c < (-a + b W₀(1/e))/(ab)`. -/
theorem example_3_2_disconnects₁ (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    (Nat.card (ConnectedComponents ((convRegion (pab a b ha hb).T c)ᶜ : Set ℂ)) = 2 ↔
      a < b * lambertW₀ (Real.exp (-1)) ∧ c < (-a + b * lambertW₀ (Real.exp (-1))) / (a * b)) ∧
    Nat.card (ConnectedComponents ((convRegion (pab a b ha hb).T c)ᶜ : Set ℂ)) ≤ 2 := by
  have h := condition_iff ha hb hc one_pos (lambertW₀ (Real.exp (-1)))
  rw [one_mul] at h
  rw [example_3_2_region₁ ha hb hc, region2_holes ha hb hc one_pos, ← h, Nat.cast_one, one_mul]
  split_ifs with h1 <;> simp [h1]

/-- **Example 3.2 for `T₂`**: the complement of the region of convergence is disconnected, with two
components, iff `a < 2b W₀(1/e)` and `c < (-a + 2b W₀(1/e))/(ab)`. -/
theorem example_3_2_disconnects₂ (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    (Nat.card (ConnectedComponents ((convRegion (T2 ha hb).T c)ᶜ : Set ℂ)) = 2 ↔
      a < 2 * b * lambertW₀ (Real.exp (-1)) ∧
        c < (-a + 2 * b * lambertW₀ (Real.exp (-1))) / (a * b)) ∧
    Nat.card (ConnectedComponents ((convRegion (T2 ha hb).T c)ᶜ : Set ℂ)) ≤ 2 := by
  have h := condition_iff ha hb hc two_pos (lambertW₀ (Real.exp (-1)))
  rw [example_3_2_region₂ ha hb hc, region2_holes ha hb hc two_pos, ← h, Nat.cast_ofNat]
  split_ifs with h1 <;> simp [h1]

/-- **The bottom part of Fig. 6**: for `P_{1,4}` the complement of the region is disconnected iff
`c < W₀(1/e) - 1/4`. -/
theorem figure_6 (hc : 0 ≤ c) :
    Nat.card (ConnectedComponents
      ((convRegion (pab 1 4 one_pos four_pos).T c)ᶜ : Set ℂ)) = 2 ↔
      c < lambertW₀ (Real.exp (-1)) - 1 / 4 := by
  rw [(example_3_2_disconnects₁ one_pos four_pos hc).1, lt_div_iff₀ (by norm_num)]
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; constructor <;> linarith

/-! ### The numbers `R₁`, `R₂` -/

/-- The argument of the `W` function in `R₁`, `R₂`. -/
noncomputable def argR (a b c : ℝ) : ℝ :=
  -(a / (2 * b) + a * c / 2) * Real.exp (a / (2 * b) + a * c / 2)

/-- `R₁`, with the principal branch. -/
noncomputable def R1 (a b c : ℝ) : ℝ := (-a - 2 * b * lambertW₀ (argR a b c)) / (a * b)

/-- `R₂`, with the branch `W₋₁`. -/
noncomputable def R2 (a b c : ℝ) : ℝ := (-a - 2 * b * lambertWm (argR a b c)) / (a * b)

/-- The complement for `T₂` is disconnected iff the argument in `R₁`, `R₂` is *larger* than
`-1/e`. At `-1/e` itself the two pieces of the complement touch. -/
theorem argR_gt_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    -Real.exp (-1) < argR a b c ↔ a / (2 * b) * (1 + b * c) < lambertW₀ (Real.exp (-1)) := by
  have hv : a / (2 * b) * (1 + b * c) = a / (2 * b) + a * c / 2 := by field_simp
  have hpos : 0 < a / (2 * b) + a * c / 2 := by positivity
  rw [lt_lambertW₀_iff (by linarith [Real.exp_pos (-1)]) (by rw [hv]; linarith), hv, argR, mulExp,
    neg_mul, neg_lt_neg_iff]

/-- **Example 3.2, `R₁` and `R₂`.** If the complement of the region of `T₂` is disconnected, then
`R₁` and `R₂` are positive, and the real points of the boundary to the left of `-1/b` are
`-(R₁ + 2/b)` and `-(R₂ + 2/b)`. -/
theorem example_3_2_R (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (h : a / (2 * b) * (1 + b * c) < lambertW₀ (Real.exp (-1))) :
    0 < R1 a b c ∧ 0 < R2 a b c ∧ ∀ x < -1 / b,
      Real.exp (a * x) * (1 + b * x) ^ 2 = Real.exp (a * c) * (1 + b * c) ^ 2 ↔
        x = -(R1 a b c + 2 / b) ∨ x = -(R2 a b c + 2 / b) := by
  have h1 := (argR_gt_iff ha hb hc).2 h
  have hv : a / (2 * b) * (1 + b * c) = a / (2 * b) + a * c / 2 := by field_simp
  set v := a / (2 * b) + a * c / 2
  set w := a / (2 * b)
  have hw : 0 < w := by positivity
  have hwv : w ≤ v := le_add_of_nonneg_right (by positivity)
  have hneg : argR a b c < 0 := by
    have : 0 < v * Real.exp v := mul_pos (hw.trans_le hwv) (Real.exp_pos _)
    change -v * Real.exp v < 0; linarith
  have hv1 : v < 1 := by rw [← hv]; exact h.trans lambertW₀_inv_exp.2
  have hWm := lambertWm_spec h1.le hneg
  have hW0 : lambertW₀ (argR a b c) < -w := by
    rw [lambertW₀_lt_iff h1.le (by linarith)]
    change -v * Real.exp v < -w * Real.exp (-w)
    have h2 : Real.exp (-w) < Real.exp v := Real.exp_lt_exp.2 (by linarith)
    nlinarith [Real.exp_pos (-w), Real.exp_pos v]
  have hpos : ∀ W, W < -w → 0 < (-a - 2 * b * W) / (a * b) := fun W hW ↦ by
    have h2 : 2 * b * W < 2 * b * -w := mul_lt_mul_of_pos_left hW (by positivity)
    have h3 : 2 * b * w = a := by simp only [w]; field_simp
    exact div_pos (by linarith) (by positivity)
  refine ⟨hpos _ hW0, hpos _ (hWm.1.trans_lt (by linarith)), fun x hx ↦ ?_⟩
  have hx1 : 1 + b * x < 0 := by rw [lt_div_iff₀ hb] at hx; linarith
  have hroot : ∀ W, x = -((-a - 2 * b * W) / (a * b) + 2 / b) ↔ w * (1 + b * x) = W := fun W ↦ by
    simp only [w]
    constructor
    · rintro rfl; field_simp; ring
    · rintro rfl; field_simp; ring
  rw [R1, R2, hroot, hroot, ← mulExp_eq_iff h1.le hneg]
  have e1 : Real.exp (a * x) * (1 + b * x) ^ 2 =
      (Real.exp (a * x / 2) * -(1 + b * x)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, neg_sq]; congr 2; push_cast; ring
  have e2 : Real.exp (a * c) * (1 + b * c) ^ 2 = (Real.exp (a * c / 2) * (1 + b * c)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [e1, e2, sq_eq_sq₀ (mul_nonneg (Real.exp_pos _).le (by linarith)) (by positivity)]
  have e3 : mulExp (w * (1 + b * x)) =
      -(w * Real.exp w) * (Real.exp (a * x / 2) * -(1 + b * x)) := by
    have : w * (1 + b * x) = w + a * x / 2 := by simp only [w]; field_simp
    rw [mulExp, this, Real.exp_add, ← this]; ring
  have e4 : argR a b c = -(w * Real.exp w) * (Real.exp (a * c / 2) * (1 + b * c)) := by
    change -v * Real.exp v = _
    rw [← hv, show w * (1 + b * c) = w + a * c / 2 from hv, Real.exp_add,
      show w + a * c / 2 = w * (1 + b * c) from hv.symm]; ring
  rw [e3, e4, mul_right_inj' (neg_ne_zero.2 (mul_pos hw (Real.exp_pos _)).ne')]

end ErgodicLaplace
