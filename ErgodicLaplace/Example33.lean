/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Monotone
import ErgodicLaplace.Periodic
import ErgodicPSW.Example31

/-!
# Example 3.3: the irregular time scales `T₃` and `T₄`

## Main statements

* `example_3_3_T3_iInter`, `example_3_3_T4_iInter`: the region is the intersection of the three
  regions of the ergodic components.
* `example_3_3_T3`: for `T₃` and `c = 2` the region is the region of the component of `m₅ = 5`. The
  reason is that this is the *smallest* of the three regions; the union would be the region of the
  component of `m₁ = 1`.
* `example_3_3_T4`: for `T₄` and `c = .39` the region is the region of the component of the
  *smallest* graininess `.3`, and it is a proper subset of the regions of the components of `1` and
  of `21`. So the region of the component of the largest graininess is not the region of
  convergence, as the paper says, but it is too large, not too small.
* The frequency vector of the component of `1` in `T₄` is `(57, 50, 38)/145`; the paper prints
  `(57, 49, 39)/145`.
-/

open Set Filter Topology

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW

/-! ### `T₃` -/

/-- **The time scale `T₃`.** The first five extended graininesses are `7/2*, 1, 5*, 9/2, 7/4`; all
others are the values given by the labels. (The paper leaves `s₆, …, s₃₆` undefined; its formula
also applies with `m = 1`, which gives them.) -/
noncomputable def T3 : GrainSeq where
  s i := if i < 5 then ![7 / 2, 1, 5, 9 / 2, 7 / 4] (Fin.ofNat 5 i) else (val31 (c31 i)).1
  star i := (val31 (c31 i)).2
  pos i := by
    split_ifs with h
    · interval_cases i <;> simp [Fin.ofNat]
    · generalize c31 i = k; fin_cases k <;> simp [val31]
  tendsto := tendsto_sum_of_le one_pos fun i ↦ by
    split_ifs with h
    · interval_cases i <;> simp [Fin.ofNat] <;> norm_num
    · generalize c31 i = k; fin_cases k <;> simp [val31]
  maximal i h := by
    by_contra h2
    have h3 := star31_even h
    have h4 := star31_even (Bool.eq_true_of_not_eq_false h2)
    omega

theorem labelling_T3 : Labelling T3.D.g val31 c31 := fun ε hε ↦ by
  filter_upwards [eventually_ge_atTop 5] with i hi
  have h : T3.D.g i = val31 (c31 i) := by
    rw [GrainSeq.D_g]
    exact Prod.ext (by simp [T3, not_lt.2 hi]) rfl
  rw [h]
  exact ⟨by simpa using hε, rfl⟩

theorem val31_pos (k : Fin 5) : 0 < (val31 k).1 := by fin_cases k <;> simp [val31]

/-- Every value of the sequence that is not a limit value occurs only finitely often; the region is
the intersection over the ergodic components. -/
theorem example_3_3_T3_iInter {c : ℝ} (hc : 0 ≤ c) : convRegion T3.T c =
    {z | T3.T.IsRegressive (fun _ ↦ z)} ∩ ⋂ r, component val31 (fun k ↦ (w31 r k : ℝ)) c := by
  have h1 := section_3_blocks T3.D (grainSeq_zero T3) labelling_T3 val31_pos three_pos blocks31
    P31_pos hc
  refine h1.trans (congrArg _ (iInter_congr fun r ↦ ?_))
  have h : (0 : ℝ) < (![6, 11, 31] r)⁻¹ := inv_pos.2 (by fin_cases r <;> simp)
  exact component_smul val31 (fun k ↦ (w31 r k : ℝ)) h c

theorem w31_pos (r : Fin 3) (k : Fin 5) : (0 : ℝ) < w31 r k := by
  fin_cases r <;> fin_cases k <;> simp [w31]

/-- The regions of the three components of `T₃` are nested for `c = 2`: the region of `m₅ = 5` is
contained in the region of `m₂ = 2`, and this in the region of `m₁ = 1`. -/
theorem T3_nested : component val31 (fun k ↦ (w31 2 k : ℝ)) 2 ⊆
      component val31 (fun k ↦ (w31 0 k : ℝ)) 2 ∧
    component val31 (fun k ↦ (w31 0 k : ℝ)) 2 ⊆ component val31 (fun k ↦ (w31 1 k : ℝ)) 2 := by
  have hc := asympRegressive_ofReal (c := 2) zero_le_two val31_pos
  have hpair : ∀ (z : ℂ) (r : Fin 3),
      pair (fun k ↦ gapWeight 2 z (val31 k)) (fun k ↦ (w31 r k : ℝ)) =
      w31 r 0 * gapWeight 2 z (1, false) + w31 r 1 * gapWeight 2 z (2, false) +
        w31 r 2 * (3 * (2 - z.re)) + w31 r 3 * (4 * (2 - z.re)) +
        w31 r 4 * gapWeight 2 z (5, false) := fun z r ↦ by
    simp only [pair, Fin.sum_univ_five]
    simp [val31, gapWeight]; ring
  -- inside the disk of the graininess 1, the terms of `3*`, `4*`, `5`, `5` add up to at least 0
  have key : ∀ z : ℂ, AsympRegressive val31 z → 0 < gapWeight 2 z (1, false) →
      0 ≤ 7 * (2 - z.re) + 2 * gapWeight 2 z (5, false) ∧
      0 ≤ 7 * (2 - z.re) + 2 * gapWeight 2 z (5, false) + gapWeight 2 z (2, false) := by
    intro z hz hg
    have h1 : 1 + ((1 : ℝ) : ℂ) * z ≠ 0 := hz 0 rfl
    have h2 : 1 + ((2 : ℝ) : ℂ) * z ≠ 0 := hz 1 rfl
    have h5 : 1 + ((5 : ℝ) : ℂ) * z ≠ 0 := hz 4 rfl
    have h3 : ‖1 + ((1 : ℝ) : ℂ) * z‖ < 3 := by
      have := (gapWeight_nonpos_iff one_pos zero_le_two h1).not.1 (not_le.2 hg)
      linarith [not_le.1 this]
    have hns : ∀ a : ℝ, ‖1 + (a : ℂ) * z‖ ^ 2 = (1 + a * z.re) ^ 2 + (a * z.im) ^ 2 := fun a ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h4 : (1 + z.re) ^ 2 + z.im ^ 2 < 9 := by
      have := hns 1
      rw [one_mul, one_mul] at this
      nlinarith [norm_nonneg (1 + ((1 : ℝ) : ℂ) * z)]
    have hx : z.re < 2 := by nlinarith [sq_nonneg z.im]
    have hlog : ∀ a : ℝ, 0 < a → 1 + (a : ℂ) * z ≠ 0 → ∀ q : ℝ,
        (1 + a * z.re) ^ 2 + (a * z.im) ^ 2 ≤ (1 + 2 * a) ^ 2 * (1 + q) →
        -q ≤ 2 * gapWeight 2 z (a, false) := by
      intro a ha hne q hq
      have hp : 0 < ‖1 + (a : ℂ) * z‖ := norm_pos_iff.2 hne
      have hc1 : ‖(1 : ℂ) + (a : ℂ) * ((2 : ℝ) : ℂ)‖ = 1 + 2 * a := by
        have : (1 : ℂ) + (a : ℂ) * ((2 : ℝ) : ℂ) = ((1 + 2 * a : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hpos : 0 < ‖1 + (a : ℂ) * z‖ ^ 2 / (1 + 2 * a) ^ 2 := by positivity
      have e : 2 * gapWeight 2 z (a, false) =
          -Real.log (‖1 + (a : ℂ) * z‖ ^ 2 / (1 + 2 * a) ^ 2) := by
        rw [gapWeight, weight_false, weight_false, hc1, Real.log_div (by positivity)
          (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
      rw [e, neg_le_neg_iff]
      have h6 := Real.log_le_sub_one_of_pos hpos
      have h7 : ‖1 + (a : ℂ) * z‖ ^ 2 / (1 + 2 * a) ^ 2 ≤ 1 + q := by
        rw [div_le_iff₀ (by positivity), hns]; linarith
      linarith
    have l5 := hlog 5 (by norm_num) h5 (40 * (2 - z.re) / 121) (by nlinarith)
    have l2 := hlog 2 two_pos h2 (4 * (2 - z.re) / 25) (by nlinarith)
    constructor <;> linarith
  have h12 : ∀ z : ℂ, AsympRegressive val31 z → gapWeight 2 z (1, false) ≤ 0 →
      gapWeight 2 z (2, false) ≤ 0 := fun z hz h ↦ by
    have h1 : 1 + ((1 : ℝ) : ℂ) * z ≠ 0 := hz 0 rfl
    have h2 : 1 + ((2 : ℝ) : ℂ) * z ≠ 0 := hz 1 rfl
    exact (gapWeight_nonpos_iff two_pos zero_le_two h2).2
      (hilger_mono one_pos one_le_two ((gapWeight_nonpos_iff one_pos zero_le_two h1).1 h))
  constructor
  · intro z hz
    have hreg := asympRegressive_of_mem (w31_pos 2) hz
    rw [mem_component_iff hc hreg, hpair] at hz ⊢
    simp only [w31, Matrix.cons_val] at hz ⊢
    push_cast at hz ⊢
    rcases le_or_gt (gapWeight 2 z (1, false)) 0 with h | h
    · have := h12 z hreg h
      linarith
    · obtain ⟨k1, k2⟩ := key z hreg h
      linarith
  · intro z hz
    have hreg := asympRegressive_of_mem (w31_pos 0) hz
    rw [mem_component_iff hc hreg, hpair] at hz ⊢
    simp only [w31, Matrix.cons_val] at hz ⊢
    push_cast at hz ⊢
    rcases le_or_gt (gapWeight 2 z (1, false)) 0 with h | h
    · linarith
    · obtain ⟨k1, k2⟩ := key z hreg h
      linarith

/-- **Example 3.3, `T₃`**: for `c = 2` the region is determined by the ergodic component of
`m₅ = 5`, because its region is the smallest one. -/
theorem example_3_3_T3 : convRegion T3.T 2 = {z | T3.T.IsRegressive (fun _ ↦ z)} ∩
    component val31 (fun k ↦ (w31 2 k : ℝ)) 2 := by
  rw [example_3_3_T3_iInter zero_le_two]
  congr 1
  refine Subset.antisymm (iInter_subset _ 2) (subset_iInter fun r ↦ ?_)
  fin_cases r
  exacts [T3_nested.1, T3_nested.1.trans T3_nested.2, Subset.rfl]

/-! ### `T₄` -/

/-- `M_∞ = {.3, 1, 21}`. -/
noncomputable def val4 : Fin 3 → ℝ × Bool := ![(3 / 10, false), (1, false), (21, false)]

/-- The labels of `T₄`; `i` is the paper's `n - 1`. -/
def c4 (i : ℕ) : Fin 3 :=
  if i < 100 then if i < 4 then 1 else if i < 60 then 0 else 2
  else if i < 145 * 10 ^ (Nat.log 10 i - 2) then 1
  else if i < 658 * 10 ^ (Nat.log 10 i - 2) then 0
  else 2

/-- **The time scale `T₄`** with the graininesses `.3, 1, 21`. -/
noncomputable def T4 : GrainSeq :=
  GrainSeq.ofLabels ![3 / 10, 1, 21] (fun k ↦ by fin_cases k <;> simp) c4

theorem labels_T4 (n : ℕ) : T4.D.g n = val4 (c4 n) := by
  rw [GrainSeq.D_g]
  change (![3 / 10, 1, 21] (c4 n), false) = val4 (c4 n)
  generalize c4 n = k
  fin_cases k <;> simp [val4]

theorem log4 {j i : ℕ} (h1 : 100 * 10 ^ j ≤ i) (h2 : i < 1000 * 10 ^ j) :
    Nat.log 10 i - 2 = j := by
  rw [Nat.log_eq_of_pow_le_of_lt_pow (m := j + 2) (by rw [pow_add]; omega)
    (by rw [pow_succ, pow_add]; omega)]
  omega

theorem c4_first {j i : ℕ} (h1 : 100 * 10 ^ j ≤ i) (h2 : i < 145 * 10 ^ j) : c4 i = 1 := by
  have h := Nat.one_le_pow j 10 (by norm_num)
  simp only [c4]
  rw [log4 h1 (by omega), ite_eq_right (by omega), ite_eq_left h2]

theorem c4_mid {j i : ℕ} (h1 : 145 * 10 ^ j ≤ i) (h2 : i < 658 * 10 ^ j) : c4 i = 0 := by
  have h := Nat.one_le_pow j 10 (by norm_num)
  simp only [c4]
  rw [log4 (j := j) (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left h2]

theorem c4_last {j i : ℕ} (h1 : 658 * 10 ^ j ≤ i) (h2 : i < 1000 * 10 ^ j) : c4 i = 2 := by
  have h := Nat.one_le_pow j 10 (by norm_num)
  simp only [c4]
  rw [log4 (j := j) (by omega) h2, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

/-- The run ends `100·10^j`, `145·10^j`, `658·10^j`. -/
def ends4 (i : ℕ) : ℕ := (if i % 3 = 0 then 100 else if i % 3 = 1 then 145 else 658) * 10 ^ (i / 3)

theorem ends4_0 (j : ℕ) : ends4 (3 * j) = 100 * 10 ^ j := by simp [ends4]

theorem ends4_1 (j : ℕ) : ends4 (3 * j + 1) = 145 * 10 ^ j := by
  simp [ends4, show (3 * j + 1) / 3 = j by omega, show (3 * j + 1) % 3 = 1 by omega]

theorem ends4_2 (j : ℕ) : ends4 (3 * j + 2) = 658 * 10 ^ j := by
  simp [ends4, show (3 * j + 2) / 3 = j by omega, show (3 * j + 2) % 3 = 2 by omega]

theorem ends4_3 (j : ℕ) : ends4 (3 * j + 2 + 1) = 1000 * 10 ^ j := by
  rw [show 3 * j + 2 + 1 = 3 * (j + 1) by ring, ends4_0, pow_succ]; ring

theorem ends4_strictMono : StrictMono ends4 := strictMono_nat_of_lt_succ fun i ↦ by
  obtain ⟨j, rfl | rfl | rfl⟩ := exists_third i <;> have h := Nat.one_le_pow j 10 (by norm_num)
  · rw [ends4_0, ends4_1]; omega
  · rw [ends4_1, ends4_2]; omega
  · rw [ends4_2, ends4_3]; omega

/-- The weights of `.3, 1, 21` for the three ergodic components: `(57, 5, 38)` for `21`,
`(57, 50, 38)` for `1` and `(570, 50, 38)`, that is `(285, 25, 19)`, for `.3`. -/
def w4 : Fin 3 → Fin 3 → ℕ := ![![57, 5, 38], ![57, 50, 38], ![570, 50, 38]]

/-- The deviation from the limiting counts. -/
def dev4 : Fin 3 → ℤ := ![-1, -1, 2]

theorem cnt4_1 {j : ℕ} {k : Fin 3} (h : (cnt c4 (100 * 10 ^ j) k : ℤ) = 10 ^ j * w4 0 k + dev4 k) :
    (cnt c4 (145 * 10 ^ j) k : ℤ) = 10 ^ j * w4 1 k + dev4 k := by
  rw [cnt_run (fun i ↦ c4_first (j := j)) (by omega) le_rfl,
    show 145 * 10 ^ j - 100 * 10 ^ j = 45 * 10 ^ j by omega]
  push_cast
  rw [h]
  fin_cases k <;> simp [w4] <;> ring

theorem cnt4_2 {j : ℕ} {k : Fin 3} (h : (cnt c4 (100 * 10 ^ j) k : ℤ) = 10 ^ j * w4 0 k + dev4 k) :
    (cnt c4 (658 * 10 ^ j) k : ℤ) = 10 ^ j * w4 2 k + dev4 k := by
  rw [cnt_run (fun i ↦ c4_mid (j := j)) (by omega) le_rfl,
    show 658 * 10 ^ j - 145 * 10 ^ j = 513 * 10 ^ j by omega]
  push_cast
  rw [cnt4_1 h]
  fin_cases k <;> simp [w4] <;> ring

theorem cnt4_0 (j : ℕ) (k : Fin 3) :
    (cnt c4 (100 * 10 ^ j) k : ℤ) = 10 ^ j * w4 0 k + dev4 k := by
  induction j with
  | zero => fin_cases k <;> decide +kernel
  | succ j ih =>
    rw [show 100 * 10 ^ (j + 1) = 1000 * 10 ^ j by ring,
      cnt_run (fun i ↦ c4_last (j := j)) (by omega) le_rfl,
      show 1000 * 10 ^ j - 658 * 10 ^ j = 342 * 10 ^ j by omega]
    push_cast
    rw [cnt4_2 ih]
    fin_cases k <;> simp [w4, pow_succ] <;> ring

/-- **The limiting vectors of coupled relative frequencies of `T₄`** in the order `21, 1, .3`:
`(57, 5, 38)/100`, `(57, 50, 38)/145` and `(570, 50, 38)/658 = (285, 25, 19)/329`. -/
noncomputable def P4 (r : Fin 3) (k : Fin 3) : ℝ := (![100, 145, 658] r)⁻¹ * w4 r k

theorem tendsto_P4 {N w : ℝ} (hN : 0 < N) (e : ℝ) :
    Tendsto (fun j : ℕ ↦ (10 ^ j * w + e) / (N * 10 ^ j)) atTop (𝓝 (N⁻¹ * w)) := by
  have h1 : Tendsto (fun j : ℕ ↦ ((10 : ℝ) ^ j)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).inv_tendsto_atTop
  have h2 := (h1.const_mul (N⁻¹ * e)).const_add (N⁻¹ * w)
  rw [mul_zero, add_zero] at h2
  refine h2.congr fun j ↦ ?_
  have : (10 : ℝ) ^ j ≠ 0 := by positivity
  field_simp

noncomputable def blocks4 : Blocks c4 3 P4 := by
  refine Blocks.ofRuns ends4_strictMono
    (L := fun i ↦ if i % 3 = 0 then 1 else if i % 3 = 1 then 0 else 2)
    (fun i n h1 h2 ↦ ?_) fun r ↦ tendsto_pi_nhds.2 fun k ↦ ?_
  · obtain ⟨j, rfl | rfl | rfl⟩ := exists_third i
    · rw [ends4_0] at h1; rw [ends4_1] at h2
      simpa using c4_first h1 h2
    · rw [ends4_1] at h1; rw [ends4_2] at h2
      simpa [show (3 * j + 1) % 3 = 1 by omega] using c4_mid h1 h2
    · rw [ends4_2] at h1; rw [ends4_3] at h2
      simpa [show (3 * j + 2) % 3 = 2 by omega] using c4_last h1 h2
  · have hcast : ∀ {n : ℕ} {j : ℕ} {r : Fin 3}, (cnt c4 n k : ℤ) = 10 ^ j * w4 r k + dev4 k →
        (cnt c4 n k : ℝ) = 10 ^ j * w4 r k + dev4 k := fun h ↦ by exact_mod_cast h
    fin_cases r
    · refine (tendsto_P4 (N := 100) (by norm_num) (dev4 k)).congr fun j ↦ ?_
      change _ = cfreq c4 (ends4 (3 * j)) k
      rw [ends4_0, cfreq_eq, hcast (cnt4_0 j k)]; push_cast; rfl
    · refine (tendsto_P4 (N := 145) (by norm_num) (dev4 k)).congr fun j ↦ ?_
      change _ = cfreq c4 (ends4 (3 * j + 1)) k
      rw [ends4_1, cfreq_eq, hcast (cnt4_1 (cnt4_0 j k))]; push_cast; rfl
    · refine (tendsto_P4 (N := 658) (by norm_num) (dev4 k)).congr fun j ↦ ?_
      change _ = cfreq c4 (ends4 (3 * j + 2)) k
      rw [ends4_2, cfreq_eq, hcast (cnt4_2 (cnt4_0 j k))]; push_cast; rfl

theorem val4_pos (k : Fin 3) : 0 < (val4 k).1 := by fin_cases k <;> simp [val4]

theorem w4_pos (r : Fin 3) (k : Fin 3) : (0 : ℝ) < w4 r k := by
  fin_cases r <;> fin_cases k <;> simp [w4]

/-- **Example 3.3, `T₄`**: the region is the intersection over the three ergodic components. -/
theorem example_3_3_T4_iInter {c : ℝ} (hc : 0 ≤ c) :
    convRegion T4.T c = ⋂ r, component val4 (fun k ↦ (w4 r k : ℝ)) c := by
  have h0 : ∀ r : Fin 3, (0 : ℝ) < (![100, 145, 658] r)⁻¹ := fun r ↦ by
    refine inv_pos.2 ?_; fin_cases r <;> simp
  rw [section_3_blocks T4.D (grainSeq_zero T4) (labelling_of_eq labels_T4) val4_pos three_pos
      blocks4
    (fun r k ↦ mul_pos (h0 r) (w4_pos r k)) hc]
  have h1 : ⋂ r, component val4 (P4 r) c = ⋂ r, component val4 (fun k ↦ (w4 r k : ℝ)) c :=
    iInter_congr fun r ↦ component_smul _ _ (h0 r) _
  rw [h1]
  refine inter_eq_right.2 fun z hz ↦ ?_
  exact isRegressive_of_mem_component (isT0_grainSeq T4) T4.D (grainSeq_zero T4) labels_T4
    (fun k ↦ (w4_pos 0 k).ne') (mem_iInter.1 hz 0)

theorem pair4 (c : ℝ) (z : ℂ) (r : Fin 3) :
    pair (fun k ↦ gapWeight c z (val4 k)) (fun k ↦ (w4 r k : ℝ)) =
      w4 r 0 * gapWeight c z (3 / 10, false) + w4 r 1 * gapWeight c z (1, false) +
        w4 r 2 * gapWeight c z (21, false) := by
  simp only [pair, Fin.sum_univ_three]
  simp [val4]

/-- The region of the component of `.3` is contained in the two others, for every `c ≥ 0`. -/
theorem T4_subset {c : ℝ} (hc : 0 ≤ c) (r : Fin 3) :
    component val4 (fun k ↦ (w4 2 k : ℝ)) c ⊆ component val4 (fun k ↦ (w4 r k : ℝ)) c := by
  intro z hz
  have hreg := asympRegressive_of_mem (w4_pos 2) hz
  have hc' := asympRegressive_ofReal hc val4_pos
  rw [mem_component_iff hc' hreg, pair4] at hz ⊢
  have h3 : 1 + ((3 / 10 : ℝ) : ℂ) * z ≠ 0 := hreg 0 rfl
  have h1 : 1 + ((1 : ℝ) : ℂ) * z ≠ 0 := hreg 1 rfl
  have h21 : 1 + ((21 : ℝ) : ℂ) * z ≠ 0 := hreg 2 rfl
  have m1 : gapWeight c z (3 / 10, false) ≤ 0 → gapWeight c z (1, false) ≤ 0 := fun h ↦
    (gapWeight_nonpos_iff one_pos hc h1).2
      (hilger_mono (by norm_num) (by norm_num) ((gapWeight_nonpos_iff (by norm_num) hc h3).1 h))
  have m2 : gapWeight c z (1, false) ≤ 0 → gapWeight c z (21, false) ≤ 0 := fun h ↦
    (gapWeight_nonpos_iff (by norm_num) hc h21).2
      (hilger_mono one_pos (by norm_num) ((gapWeight_nonpos_iff one_pos hc h1).1 h))
  simp only [w4, Matrix.cons_val] at hz ⊢
  rcases le_or_gt (gapWeight c z (3 / 10, false)) 0 with h | h
  · have k1 := m1 h
    have k2 := m2 k1
    fin_cases r <;> simp <;> norm_num at hz <;> linarith
  · rcases le_or_gt (gapWeight c z (1, false)) 0 with k1 | k1
    · have k2 := m2 k1
      fin_cases r <;> simp <;> norm_num at hz <;> linarith
    · fin_cases r <;> simp <;> norm_num at hz <;> linarith

/-- **Example 3.3, `T₄`**: the region of convergence is the region of the ergodic component of the
smallest graininess `.3`, for every `c ≥ 0`. -/
theorem example_3_3_T4 {c : ℝ} (hc : 0 ≤ c) :
    convRegion T4.T c = component val4 (fun k ↦ (w4 2 k : ℝ)) c := by
  rw [example_3_3_T4_iInter hc]
  exact Subset.antisymm (iInter_subset _ 2) (subset_iInter fun r ↦ T4_subset hc r)

theorem growth4 (r : Fin 3) (z : ℂ) : growth val4 (fun k ↦ (w4 r k : ℝ)) z =
    ‖1 + ((3 / 10 : ℝ) : ℂ) * z‖ ^ w4 r 0 * ‖1 + z‖ ^ w4 r 1 * ‖1 + 21 * z‖ ^ w4 r 2 := by
  simp only [growth, Real.rpow_natCast, Finset.sum_filter, Finset.prod_filter,
    Fin.sum_univ_three, Fin.prod_univ_three]
  simp [val4]

theorem growth4_real (r : Fin 3) (x : ℝ) : growth val4 (fun k ↦ (w4 r k : ℝ)) (x : ℂ) =
    |1 + 3 / 10 * x| ^ w4 r 0 * |1 + x| ^ w4 r 1 * |1 + 21 * x| ^ w4 r 2 := by
  rw [growth4]
  have h1 : (1 : ℂ) + ((3 / 10 : ℝ) : ℂ) * x = ((1 + 3 / 10 * x : ℝ) : ℂ) := by push_cast; ring
  have h2 : (1 : ℂ) + x = ((1 + x : ℝ) : ℂ) := by push_cast; ring
  have h3 : (1 : ℂ) + 21 * x = ((1 + 21 * x : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, h3]
  simp only [Complex.norm_real, Real.norm_eq_abs]

theorem not_lt_of_bounds {a u w A B C D : ℝ} (h1 : u ≤ a) (h2 : 1 ≤ w) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (h : a * A * B ≤ C * D) : ¬w * C * D < u * A * B := by
  have h3 : u * A * B ≤ a * A * B := by gcongr
  have h4 : 1 * (C * D) ≤ w * (C * D) := by gcongr
  rw [not_lt, mul_assoc w]
  linarith

theorem not_lt_at_neg_five (n : ℕ) {P : Prop}
    (h : P ↔ (1117 / 1000 : ℝ) ^ (n + 250) * (139 / 100) ^ 50 * (919 / 100) ^ 38 <
      (1 / 2) ^ (n + 250) * 4 ^ 50 * 104 ^ 38) : ¬P := by
  rw [h]
  refine not_lt_of_bounds (a := (1 / 2) ^ 250)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left _ _))
    (one_le_pow₀ (by norm_num)) (by positivity) (by positivity) (by positivity) (by positivity) ?_
  norm_num

/-- **Example 3.3, `T₄`, `c = .39`**: the regions of the components of `21` and of `1` are strictly
larger than the region of convergence; both contain the point `-5`, at which the condition (2.1)
fails. So neither may be used as an estimate for the region of convergence. -/
theorem example_3_3_T4_proper (r : Fin 3) (hr : r ≠ 2) :
    convRegion T4.T (39 / 100) ⊂ component val4 (fun k ↦ (w4 r k : ℝ)) (39 / 100) := by
  rw [example_3_3_T4 (by norm_num)]
  refine ⟨T4_subset (by norm_num) r, fun h ↦ ?_⟩
  have e1 : |1 + 3 / 10 * (39 / 100 : ℝ)| = 1117 / 1000 := by norm_num [abs_of_pos]
  have e2 : |1 + (39 / 100 : ℝ)| = 139 / 100 := by norm_num [abs_of_pos]
  have e3 : |1 + 21 * (39 / 100 : ℝ)| = 919 / 100 := by norm_num [abs_of_pos]
  have e4 : |1 + 3 / 10 * (-5 : ℝ)| = 1 / 2 := by norm_num [abs_of_neg]
  have e5 : |1 + (-5 : ℝ)| = 4 := by norm_num [abs_of_neg]
  have e6 : |1 + 21 * (-5 : ℝ)| = 104 := by norm_num [abs_of_neg]
  have hmem : ∀ (r : Fin 3) (p q s : ℕ), w4 r 0 = p → w4 r 1 = q → w4 r 2 = s →
      (((-5 : ℝ) : ℂ) ∈ component val4 (fun k ↦ (w4 r k : ℝ)) (39 / 100) ↔
      (1117 / 1000 : ℝ) ^ p * (139 / 100) ^ q * (919 / 100) ^ s <
        (1 / 2) ^ p * 4 ^ q * 104 ^ s) := fun r p q s hp hq hs ↦ by
    have h1 := growth4_real r (39 / 100)
    have h2 := growth4_real r (-5)
    rw [e1, e2, e3, hp, hq, hs] at h1
    rw [e4, e5, e6, hp, hq, hs] at h2
    rw [← h1, ← h2]
    rfl
  have h1 : ((-5 : ℝ) : ℂ) ∈ component val4 (fun k ↦ (w4 r k : ℝ)) (39 / 100) := by
    have hr' : ∀ r : Fin 3, r ≠ 2 → r = 0 ∨ r = 1 := by decide
    rcases hr' r hr with rfl | rfl
    · rw [hmem 0 57 5 38 rfl rfl rfl]; norm_num
    · rw [hmem 1 57 50 38 rfl rfl rfl]; norm_num
  obtain ⟨p, hp⟩ : ∃ p, w4 2 0 = p + 250 := ⟨320, by simp [w4]⟩
  have h2 := h h1
  exact not_lt_at_neg_five p (hmem 2 (p + 250) 50 38 hp (by simp [w4]) (by simp [w4])) h2

end ErgodicLaplace
