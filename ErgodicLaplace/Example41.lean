/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Bilateral
import ErgodicLaplace.Periodic

/-!
# Example 4.1

`T⁺` has the extended graininesses `2*, 4, 4, 5, 5, 5` in each period of length `25`, and `T⁻`,
read from `0` to the left, has `3*, 2, 2, 1, 1, 1, 1` in each period of length `11`.

## Main statements

* `example_4_1_carrier`: the time scale is the set printed in the paper.
* `example_4_1_pos`, `example_4_1_neg`: the two regions for all orders `c⁺`, `c⁻`.
* `example_4_1_overlap`: for `c⁺ = c⁻ = 5` the regions overlap, unlike for `ℝ` and `hℤ`; but no
  positive real number lies in the overlap.
* `example_4_1_strip`: for `c⁺ = 5`, `c⁻ = 6` they overlap also on the real axis.
* `example_4_1_converges`: absolute convergence of the bilateral transform on the overlap.
-/

open Set Filter Topology

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW

/-! ### Gluing two time scales at `0` -/

/-- `A ∪ (-B)`. -/
def glue (A B : TimeScale) : TimeScale where
  carrier := (A : Set ℝ) ∪ (reflect B : Set ℝ)
  isClosed' := A.isClosed.union (reflect B).isClosed
  nonempty' := A.nonempty.mono subset_union_left

theorem mem_glue {A B : TimeScale} {t : ℝ} : t ∈ glue A B ↔ t ∈ A ∨ -t ∈ B := Iff.rfl

theorem reflect_glue (A B : TimeScale) : reflect (glue A B) = glue B A :=
  TimeScale.ext fun t ↦ by rw [mem_reflect, mem_glue, mem_glue, neg_neg, or_comm]

/-- A decomposition of `A ⊆ [0, ∞)` starting at `0` is one of `A ∪ (-B)`. -/
def glueD {A B : TimeScale} (hB : ∀ t ∈ B, 0 ≤ t) (D : Decomposition A) (h0 : D.t 0 = 0) :
    Decomposition (glue A B) where
  t := D.t
  star := D.star
  strictMono := D.strictMono
  tendsto := D.tendsto
  mem n := Or.inl (D.mem n)
  interval n h _ hx := Or.inl (D.interval n h hx)
  jump n h := by
    have hlt := D.lt_succ n
    have h1 : 0 ≤ D.t n := h0.symm.trans_le (D.strictMono.monotone n.zero_le)
    refine ((glue A B).sigma_le_of_lt (Or.inl (D.mem _)) hlt).antisymm ?_
    rw [(glue A B).sigma_eq_sInf ⟨_, Or.inl (D.mem _), hlt⟩]
    refine le_csInf ⟨_, Or.inl (D.mem _), hlt⟩ ?_
    rintro x ⟨hx | hx, hnx⟩
    · rw [← D.jump n h]; exact A.sigma_le_of_lt hx hnx
    · linarith [hB _ hx]
  maximal := D.maximal

/-! ### The time scale -/

/-- The labels of `T⁺`: `2*, 4, 4, 5, 5, 5`. -/
def l41 (n : ℕ) : Fin 3 := ![0, 1, 1, 2, 2, 2] (Fin.ofNat 6 n)

/-- The labels of `T⁻`: `3*, 2, 2, 1, 1, 1, 1`. -/
def l41' (n : ℕ) : Fin 3 := ![0, 2, 2, 1, 1, 1, 1] (Fin.ofNat 7 n)

/-- The asymptotic extended graininesses `2*, 4, 5` of `T⁺`. -/
def val41 : Fin 3 → ℝ × Bool := ![(2, true), (4, false), (5, false)]

/-- The asymptotic extended graininesses `3*, 1, 2` of `T⁻`. -/
def val41' : Fin 3 → ℝ × Bool := ![(3, true), (1, false), (2, false)]

theorem val41_pos (k : Fin 3) : 0 < (val41 k).1 := by fin_cases k <;> simp [val41]
theorem val41'_pos (k : Fin 3) : 0 < (val41' k).1 := by fin_cases k <;> simp [val41']

theorem l41_zero {n : ℕ} (h : (val41 (l41 n)).2 = true) : n % 6 = 0 := by
  have h1 : ∀ r : Fin 6, (val41 (![0, 1, 1, 2, 2, 2] r)).2 = true → (r : ℕ) = 0 := by
    intro r; fin_cases r <;> simp [val41]
  exact h1 _ h

theorem l41'_zero {n : ℕ} (h : (val41' (l41' n)).2 = true) : n % 7 = 0 := by
  have h1 : ∀ r : Fin 7, (val41' (![0, 2, 2, 1, 1, 1, 1] r)).2 = true → (r : ℕ) = 0 := by
    intro r; fin_cases r <;> simp [val41']
  exact h1 _ h

theorem l41_period (n : ℕ) : l41 (n + 6) = l41 n := by simp [l41, Fin.ofNat]
theorem l41'_period (n : ℕ) : l41' (n + 7) = l41' n := by simp [l41', Fin.ofNat]

/-- `T⁺`. -/
noncomputable def G41 : GrainSeq where
  s n := (val41 (l41 n)).1
  star n := (val41 (l41 n)).2
  pos n := val41_pos _
  tendsto := tendsto_sum_of_le one_pos fun n ↦ by
    generalize l41 n = k; fin_cases k <;> simp [val41]
  maximal n h := by
    by_contra h2
    have h3 := l41_zero h
    have h4 := l41_zero (Bool.eq_true_of_not_eq_false h2)
    omega

/-- `-T⁻`. -/
noncomputable def G41' : GrainSeq where
  s n := (val41' (l41' n)).1
  star n := (val41' (l41' n)).2
  pos n := val41'_pos _
  tendsto := tendsto_sum_of_le one_pos fun n ↦ by
    generalize l41' n = k; fin_cases k <;> simp [val41']
  maximal n h := by
    by_contra h2
    have h3 := l41'_zero h
    have h4 := l41'_zero (Bool.eq_true_of_not_eq_false h2)
    omega

/-- **The time scale of Example 4.1.** -/
noncomputable def T41 : TimeScale := glue G41.T G41'.T

/-- The points of a periodic sequence of extended graininesses. -/
theorem pt_periodic (G : GrainSeq) {K : ℕ} (hs : ∀ n, G.s (n + K) = G.s n) (q r : ℕ) :
    G.pt (q * K + r) = q * G.pt K + G.pt r := by
  have h1 : ∀ r, G.pt (r + K) = G.pt K + G.pt r := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [show r + 1 + K = r + K + 1 by ring, G.pt_succ, ih, hs, G.pt_succ]; ring
  induction q with
  | zero => simp
  | succ q ih => rw [show (q + 1) * K + r = q * K + r + K by ring, h1, ih]; push_cast; ring

theorem mem_periodic (G : GrainSeq) {K : ℕ} (hK : 0 < K) (hs : ∀ n, G.s (n + K) = G.s n)
    (hstar : ∀ n, G.star (n + K) = G.star n) {x : ℝ} :
    x ∈ G.T ↔ ∃ q : ℕ, ∃ r < K, x - q * G.pt K ∈ G.block r := by
  have hstar' : ∀ q r, G.star (q * K + r) = G.star r := fun q r ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [show (q + 1) * K + r = q * K + r + K by ring, hstar, ih]
  have key : ∀ q r, x ∈ G.block (q * K + r) ↔ x - q * G.pt K ∈ G.block r := fun q r ↦ by
    rw [G.mem_block, G.mem_block, hstar', pt_periodic G hs, add_assoc, pt_periodic G hs,
      sub_eq_iff_eq_add', le_sub_iff_add_le', sub_le_iff_le_add']
  rw [G.mem_T]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n / K, n % K, Nat.mod_lt _ hK, ?_⟩
    rwa [← key, mul_comm, Nat.div_add_mod]
  · rintro ⟨q, r, -, h⟩
    exact ⟨_, (key q r).2 h⟩

theorem mem_G41 {x : ℝ} : x ∈ G41.T ↔ ∃ n : ℕ, x ∈ Icc (25 * (n : ℝ)) (25 * n + 2) ∪
    {25 * (n : ℝ) + 6, 25 * (n : ℝ) + 10, 25 * (n : ℝ) + 15, 25 * (n : ℝ) + 20} := by
  have hp : G41.pt 1 = 2 ∧ G41.pt 2 = 6 ∧ G41.pt 3 = 10 ∧ G41.pt 4 = 15 ∧
      G41.pt 5 = 20 ∧ G41.pt 6 = 25 := by
    simp [GrainSeq.pt, Finset.sum_range_succ, G41, l41, val41, Fin.ofNat]; norm_num
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have hst : G41.star 0 = true ∧ G41.star 1 = false ∧ G41.star 2 = false ∧ G41.star 3 = false ∧
      G41.star 4 = false ∧ G41.star 5 = false := by
    simp [G41, l41, val41, Fin.ofNat]
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hst
  have hB : ∀ y, (∃ r < 6, y ∈ G41.block r) ↔
      (0 ≤ y ∧ y ≤ 2) ∨ y = 2 ∨ y = 6 ∨ y = 10 ∨ y = 15 ∨ y = 20 := fun y ↦ by
    simp only [G41.mem_block, Nat.exists_lt_succ_right, Nat.not_lt_zero, false_and, exists_false,
      zero_add, Nat.reduceAdd, GrainSeq.pt_zero, h1, h2, h3, h4, h5, h6, s0, s1, s2, s3, s4, s5,
      Bool.false_eq_true, or_false, true_and, false_or, or_assoc]
    constructor
    · rintro (rfl | h | h)
      exacts [Or.inl ⟨le_rfl, by norm_num⟩, Or.inl h, Or.inr h]
    · rintro (h | h)
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr h)]
  rw [mem_periodic G41 (K := 6) (by norm_num) (fun n ↦ by simp [G41, l41_period])
    (fun n ↦ by simp [G41, l41_period]), h6]
  refine exists_congr fun n ↦ ?_
  rw [hB]
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_Icc]
  constructor
  · rintro (h | h | h | h | h | h)
    · left; constructor <;> linarith
    · left; constructor <;> linarith
    · right; left; linarith
    · right; right; left; linarith
    · right; right; right; left; linarith
    · right; right; right; right; linarith
  · rintro (h | h | h | h | h)
    · left; constructor <;> linarith
    · right; right; left; linarith
    · right; right; right; left; linarith
    · right; right; right; right; left; linarith
    · right; right; right; right; right; linarith

theorem mem_G41' {x : ℝ} : x ∈ G41'.T ↔ ∃ n : ℕ, x ∈ Icc (11 * (n : ℝ)) (11 * n + 3) ∪
    {11 * (n : ℝ) + 5, 11 * (n : ℝ) + 7, 11 * (n : ℝ) + 8, 11 * (n : ℝ) + 9,
      11 * (n : ℝ) + 10} := by
  have hp : G41'.pt 1 = 3 ∧ G41'.pt 2 = 5 ∧ G41'.pt 3 = 7 ∧ G41'.pt 4 = 8 ∧
      G41'.pt 5 = 9 ∧ G41'.pt 6 = 10 ∧ G41'.pt 7 = 11 := by
    simp [GrainSeq.pt, Finset.sum_range_succ, G41', l41', val41', Fin.ofNat]; norm_num
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
  have hst : G41'.star 0 = true ∧ G41'.star 1 = false ∧ G41'.star 2 = false ∧
      G41'.star 3 = false ∧ G41'.star 4 = false ∧ G41'.star 5 = false ∧ G41'.star 6 = false := by
    simp [G41', l41', val41', Fin.ofNat]
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := hst
  have hB : ∀ y, (∃ r < 7, y ∈ G41'.block r) ↔
      (0 ≤ y ∧ y ≤ 3) ∨ y = 3 ∨ y = 5 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 := fun y ↦ by
    simp only [G41'.mem_block, Nat.exists_lt_succ_right, Nat.not_lt_zero, false_and, exists_false,
      zero_add, Nat.reduceAdd, GrainSeq.pt_zero, h1, h2, h3, h4, h5, h6, h7, s0, s1, s2, s3, s4,
      s5, s6, Bool.false_eq_true, or_false, true_and, false_or, or_assoc]
    constructor
    · rintro (rfl | h | h)
      exacts [Or.inl ⟨le_rfl, by norm_num⟩, Or.inl h, Or.inr h]
    · rintro (h | h)
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr h)]
  rw [mem_periodic G41' (K := 7) (by norm_num) (fun n ↦ by simp [G41', l41'_period])
    (fun n ↦ by simp [G41', l41'_period]), h7]
  refine exists_congr fun n ↦ ?_
  rw [hB]
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_Icc]
  constructor
  · rintro (h | h | h | h | h | h | h)
    · left; constructor <;> linarith
    · left; constructor <;> linarith
    · right; left; linarith
    · right; right; left; linarith
    · right; right; right; left; linarith
    · right; right; right; right; left; linarith
    · right; right; right; right; right; linarith
  · rintro (h | h | h | h | h | h)
    · left; constructor <;> linarith
    · right; right; left; linarith
    · right; right; right; left; linarith
    · right; right; right; right; left; linarith
    · right; right; right; right; right; left; linarith
    · right; right; right; right; right; right; linarith

/-- **Example 4.1**: the time scale printed in the paper. -/
theorem example_4_1_carrier : (T41 : Set ℝ) =
    (⋃ n : ℕ, Icc (25 * (n : ℝ)) (25 * n + 2) ∪
      {25 * (n : ℝ) + 6, 25 * (n : ℝ) + 10, 25 * (n : ℝ) + 15, 25 * (n : ℝ) + 20}) ∪
    ⋃ n : ℕ, Icc (-(11 * (n : ℝ) + 3)) (-(11 * n)) ∪
      {-(11 * (n : ℝ) + 5), -(11 * (n : ℝ) + 7), -(11 * (n : ℝ) + 8), -(11 * (n : ℝ) + 9),
        -(11 * (n : ℝ) + 10)} := by
  ext x
  change x ∈ G41.T ∨ -x ∈ G41'.T ↔ _
  rw [mem_G41, mem_G41', mem_union, mem_iUnion, mem_iUnion]
  refine or_congr Iff.rfl (exists_congr fun n ↦ ?_)
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_Icc, neg_eq_iff_eq_neg]
  refine or_congr ?_ Iff.rfl
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### The regions -/

theorem forward_T41 : Forward T41 where
  zero_mem := Or.inl (isT0_grainSeq G41).zero_mem
  not_bddAbove h := (isT0_grainSeq G41).not_bddAbove (h.mono subset_union_left)

/-- The decomposition of `T⁺`. -/
noncomputable def D41 : Decomposition T41 :=
  glueD (fun _ ↦ G41'.nonneg_of_mem) G41.D (grainSeq_zero _)

/-- The decomposition of `T⁻`, read from `0` to the left. -/
theorem exists_D41' : ∃ D : Decomposition (reflect T41), D.t 0 = 0 ∧
    ∀ n, D.g n = val41' (l41' n) := by
  rw [T41, reflect_glue]
  exact ⟨glueD (fun _ ↦ G41.nonneg_of_mem) G41'.D (grainSeq_zero _), grainSeq_zero G41',
    fun n ↦ G41'.D_g n⟩

theorem D41_zero : D41.t 0 = 0 := grainSeq_zero G41

theorem D41_g (n : ℕ) : D41.g n = val41 (l41 n) := G41.D_g n

theorem cnt41 (k : Fin 3) : cnt l41 6 k = ![1, 2, 3] k := by fin_cases k <;> decide
theorem cnt41' (k : Fin 3) : cnt l41' 7 k = ![1, 4, 2] k := by fin_cases k <;> decide

theorem tendsto_periodic {ι : Type*} [Fintype ι] [DecidableEq ι] {l : ℕ → ι} {K : ℕ} (hK : 0 < K)
    (hper : ∀ i, l (i + K) = l i) {d : ι → ℕ} (hd : ∀ k, cnt l K k = d k) :
    Tendsto (cfreq l) atTop (𝓝 fun k ↦ (K : ℝ)⁻¹ * d k) := tendsto_pi_nhds.2 fun k ↦ by
  have := tendsto_freq_of_cycleCount (Q := {i | l i = k}) (d := d k) hK
    fun n ↦ by rw [cycleCount_of_periodic hper, hd]
  rwa [div_eq_inv_mul] at this

theorem norm_real {m c : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c) :
    ‖(1 : ℂ) + (m : ℂ) * (c : ℂ)‖ = 1 + m * c := by
  have : (1 : ℂ) + (m : ℂ) * c = ((1 + m * c : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem regressive_T41_iff {z : ℂ} : T41.IsRegressive (fun _ ↦ z) ↔
    1 + 4 * z ≠ 0 ∧ 1 + 5 * z ≠ 0 ∧ 1 + z ≠ 0 ∧ 1 + 2 * z ≠ 0 := by
  obtain ⟨D, h0, hg⟩ := exists_D41'
  constructor
  · intro h
    have h1 : ∀ n, D41.star n = false → 1 + (D41.s n : ℂ) * z ≠ 0 := fun n hn ↦ by
      rw [← D41.mu_jump hn]
      exact BPCh3.one_add_mu_mul_ne_zero_of_isRegressive h (D41.mem n)
    have h2 : ∀ n, D.star n = false → 1 + (D.s n : ℂ) * z ≠ 0 := fun n hn ↦ by
      rw [← mu_neg D hn]
      exact BPCh3.one_add_mu_mul_ne_zero_of_isRegressive h (neg_mem D _)
    have g1 := D41_g 1
    have g3 := D41_g 3
    have g1' := hg 1
    have g3' := hg 3
    simp only [Decomposition.g, l41, l41', val41, val41', Fin.ofNat, Prod.ext_iff] at g1 g3 g1' g3'
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := h1 1 g1.2; rw [g1.1] at this; simpa using this
    · have := h1 3 g3.2; rw [g3.1] at this; simpa using this
    · have := h2 3 g3'.2; rw [g3'.1] at this; simpa using this
    · have := h2 1 g1'.2; rw [g1'.1] at this; simpa using this
  · rintro ⟨h4, h5, h1, h2⟩
    refine isRegressive_of_jumps D D41 h0 D41_zero (fun n hn ↦ ?_) (fun n hn ↦ ?_)
    · have := hg n
      simp only [Decomposition.g] at this
      generalize l41' n = k at this
      obtain ⟨h6, h7⟩ := Prod.ext_iff.1 this
      simp only at h6 h7
      rw [h6]
      fin_cases k <;> simp_all [val41']
    · have := D41_g n
      simp only [Decomposition.g] at this
      generalize l41 n = k at this
      obtain ⟨h6, h7⟩ := Prod.ext_iff.1 this
      simp only at h6 h7
      rw [h6]
      fin_cases k <;> simp_all [val41]

/-- **Example 4.1, the region `R⁺`**, for every order `c⁺ = c`. -/
theorem example_4_1_pos {c : ℝ} (hc : 0 ≤ c) : convRegion T41 c =
    {z | T41.IsRegressive (fun _ ↦ z)} ∩ {z | Real.exp (2 * c) * ((1 + 4 * c) ^ 2 *
      (1 + 5 * c) ^ 3) < Real.exp (2 * z.re) * (‖1 + 4 * z‖ ^ 2 * ‖1 + 5 * z‖ ^ 3)} := by
  rw [section_3_tendsto D41 D41_zero (labelling_of_eq D41_g) val41_pos
    (tendsto_periodic (by norm_num) l41_period cnt41)
    (fun k ↦ by fin_cases k <;> simp) hc, component_smul _ _ (by norm_num)]
  congr 1
  ext z
  have h4 := norm_real (m := 4) (by norm_num) hc
  have h5 := norm_real (m := 5) (by norm_num) hc
  push_cast at h4 h5
  simp only [component, mem_ofPred_eq, growth, Finset.sum_filter, Finset.prod_filter,
    Fin.sum_univ_three, Fin.prod_univ_three]
  simp [val41, h4, h5]

/-- **Example 4.1, the region `R⁻`**, for every order `c⁻ = c`. -/
theorem example_4_1_neg {c : ℝ} (hc : 0 ≤ c) : convRegionNeg T41 c =
    {z | T41.IsRegressive (fun _ ↦ z)} ∩ {z | Real.exp (3 * z.re) * (‖1 + z‖ ^ 4 *
      ‖1 + 2 * z‖ ^ 2) < Real.exp (3 * c) * ((1 + c) ^ 4 * (1 + 2 * c) ^ 2)} := by
  obtain ⟨D, h0, hg⟩ := exists_D41'
  rw [section_4_tendsto D h0 (labelling_of_eq hg) val41'_pos
    (tendsto_periodic (by norm_num) l41'_period cnt41')
    (fun k ↦ by fin_cases k <;> simp) hc, componentNeg_smul _ _ (by norm_num)]
  congr 1
  ext z
  have h1 := norm_real (m := 1) (by norm_num) hc
  have h2 := norm_real (m := 2) (by norm_num) hc
  push_cast at h1 h2
  rw [one_mul, one_mul] at h1
  simp only [componentNeg, mem_ofPred_eq, growth, Finset.sum_filter, Finset.prod_filter,
    Fin.sum_univ_three, Fin.prod_univ_three]
  simp [val41', h1, h2]

/-- The point `3 + 13 i` lies in the region for `c⁺ = c⁻ = 5`. -/
theorem example_4_1_witness : (⟨3, 13⟩ : ℂ) ∈ convRegion T41 5 ∩ convRegionNeg T41 5 := by
  have hreg : T41.IsRegressive (fun _ ↦ (⟨3, 13⟩ : ℂ)) := by
    rw [regressive_T41_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Complex.re h <;> norm_num at this
  have e : ∀ a b : ℝ, ‖(1 : ℂ) + a * ⟨3, 13⟩‖ ^ 2 = (1 + a * 3) ^ 2 + (a * 13) ^ 2 := fun a _ ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have e4 := e 4 0
  have e5 := e 5 0
  have e1 := e 1 0
  have e2 := e 2 0
  push_cast at e4 e5 e1 e2
  rw [one_mul] at e1
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  rw [example_4_1_pos (by norm_num), example_4_1_neg (by norm_num)]
  refine ⟨⟨hreg, ?_⟩, ⟨hreg, ?_⟩⟩
  · rw [mem_ofPred_eq, e4]
    have h5 : (66 : ℝ) ≤ ‖(1 : ℂ) + 5 * ⟨3, 13⟩‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _); rw [e5]; norm_num
    have h6 : (66 : ℝ) ^ 3 ≤ ‖(1 : ℂ) + 5 * ⟨3, 13⟩‖ ^ 3 := by gcongr
    have h7 : Real.exp (2 * 5) = Real.exp (2 * 3) * Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h8 : Real.exp 1 ^ 4 < 2.7182818286 ^ 4 := by gcongr
    change _ < Real.exp (2 * 3) * _
    rw [h7, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
    norm_num at h8 h6 ⊢
    nlinarith
  · have h1 : ‖(1 : ℂ) + ⟨3, 13⟩‖ ^ 4 = 185 ^ 2 := by
      rw [show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 by intro x; ring, e1]; norm_num
    rw [mem_ofPred_eq, h1, e2]
    have h7 : Real.exp (3 * 5) = Real.exp (3 * 3) * Real.exp 1 ^ 6 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h8 : (2.7182818283 : ℝ) ^ 6 < Real.exp 1 ^ 6 := by gcongr
    change Real.exp (3 * 3) * _ < _
    rw [h7, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
    norm_num at h8 ⊢
    nlinarith

/-- **Example 4.1, `c⁺ = c⁻ = 5`**: the region of the bilateral transform is not empty, but it
contains no positive real number. -/
theorem example_4_1_overlap : (convRegion T41 5 ∩ convRegionNeg T41 5).Nonempty ∧
    ∀ x : ℝ, 0 ≤ x → (x : ℂ) ∉ convRegion T41 5 ∩ convRegionNeg T41 5 := by
  refine ⟨⟨_, example_4_1_witness⟩, fun x hx h ↦ ?_⟩
  rw [example_4_1_pos (by norm_num), example_4_1_neg (by norm_num)] at h
  obtain ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ := h
  have e : ∀ m : ℝ, 0 ≤ m → ‖(1 : ℂ) + m * x‖ = 1 + m * x := fun m hm ↦ norm_real hm hx
  have e4 := e 4 (by norm_num)
  have e5 := e 5 (by norm_num)
  have e1 := e 1 (by norm_num)
  have e2 := e 2 (by norm_num)
  push_cast at e4 e5 e1 e2
  rw [one_mul, one_mul] at e1
  rw [mem_ofPred_eq, e4, e5, Complex.ofReal_re] at h1
  rw [mem_ofPred_eq, e1, e2, Complex.ofReal_re] at h2
  rcases le_total x 5 with h5 | h5
  · exact absurd h1 (not_lt.2 (by gcongr))
  · exact absurd h2 (not_lt.2 (by gcongr))

/-- **Example 4.1, `c⁺ = 5`, `c⁻ = 6`**: on the positive real axis the region of the bilateral
transform is the interval `(5, 6)`. -/
theorem example_4_1_strip (x : ℝ) (hx : 0 ≤ x) :
    (x : ℂ) ∈ convRegion T41 5 ∩ convRegionNeg T41 6 ↔ 5 < x ∧ x < 6 := by
  have hreg : T41.IsRegressive (fun _ ↦ (x : ℂ)) := isRegressive_ofReal hx
  have e : ∀ m : ℝ, 0 ≤ m → ‖(1 : ℂ) + m * x‖ = 1 + m * x := fun m hm ↦ norm_real hm hx
  have e4 := e 4 (by norm_num)
  have e5 := e 5 (by norm_num)
  have e1 := e 1 (by norm_num)
  have e2 := e 2 (by norm_num)
  push_cast at e4 e5 e1 e2
  rw [one_mul, one_mul] at e1
  rw [example_4_1_pos (by norm_num), example_4_1_neg (by norm_num)]
  simp only [mem_inter_iff, mem_ofPred_eq, hreg, true_and, e4, e5, e1, e2, Complex.ofReal_re]
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hcon
    exact absurd h (not_lt.2 (by have := not_lt.1 hcon; gcongr))
  · gcongr
  · by_contra hcon
    exact absurd h (not_lt.2 (by have := not_lt.1 hcon; gcongr))
  · gcongr

/-- **Example 4.1**: the bilateral transform converges absolutely on the overlap. -/
theorem example_4_1_converges {c₁ c₂ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) {z : ℂ}
    (hz : z ∈ convRegion T41 c₁ ∩ convRegionNeg T41 c₂) {f : ℝ → ℂ} (hf : T41.IsRdContinuous f)
    (hf₁ : ExpOrder T41 c₁ f) (hf₂ : ExpOrderNeg T41 c₂ f) :
    MeasureTheory.Integrable (fun t ↦ f t * BPCh3.laplaceKernel T41 z t) T41.deltaMeasure := by
  obtain ⟨D, h0, hg⟩ := exists_D41'
  refine section_4_bilateral forward_T41 (backward D h0) ⟨5, fun t ht ht0 ↦ ?_⟩ h₁ h₂ hz hf hf₁ hf₂
  rcases mu_of_neg D h0 ht ht0 with h | ⟨n, -, h⟩
  · rw [h]; norm_num
  · have h6 := congrArg Prod.fst (hg n)
    simp only [Decomposition.g] at h6
    rw [h, h6]
    generalize l41' n = k
    fin_cases k <;> norm_num [val41']

end ErgodicLaplace
