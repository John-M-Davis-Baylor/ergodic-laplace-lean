/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Region

/-!
# Section 4: the bilateral Laplace transform

The integral over `T⁺` is the subject of Sections 2 and 3. For the integral over `T⁻` the same
averages (2.1) have to stay above a positive constant as `t → -∞`. In terms of the extended
graininesses of `T⁻`, read from `0` to the left, this is the inequality (4.3).

## Main definitions

* `reflect T`: the time scale `-T`. A decomposition of `reflect T` into maximal intervals, starting
  at `0`, describes `T⁻`.
* `convRegionNeg T c`: the `z` for which the averages are eventually at least some `α > 0`.
* `componentNeg m v c`: the solution set of (4.3).

## Main statements

* `convergesAbs_neg`, `not_convergesAbs_neg`: the integral over `T⁻` converges absolutely on
  `convRegionNeg`, and does not converge absolutely for `f = e_c(·, 0)` if the averages are
  frequently below a negative constant.
* `section_4_iInter`, `section_4_blocks`, `section_4_regular`: `convRegionNeg` as an intersection
  of solution sets of (4.3), and as a single one for regular `T⁻`. The points `z = -1/m`, for
  which (4.3) holds and `e_z` is not defined, have to be left out.
* `section_4_bilateral`: absolute convergence of (4.1) on the intersection of both regions.
* `section_4_symmetric`: if `T⁺` and `T⁻` have the same graininesses and frequencies and
  `c⁺ = c⁻`, the intersection is empty.
-/

open Set Filter Topology MeasureTheory

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW
open BPCh3 (IsT0 HasLaplace laplaceKernel)

variable {T : TimeScale}

/-! ### Reflection -/

/-- The time scale `-T`. -/
def reflect (T : TimeScale) : TimeScale where
  carrier := Neg.neg ⁻¹' (T : Set ℝ)
  isClosed' := T.isClosed.preimage continuous_neg
  nonempty' := by
    obtain ⟨t, ht⟩ := T.nonempty
    exact ⟨-t, by simpa using ht⟩

theorem mem_reflect {t : ℝ} : t ∈ reflect T ↔ -t ∈ T := Iff.rfl

/-- The filter `t → -∞` along `T`. -/
def atBotT (T : TimeScale) : Filter ℝ := atBot ⊓ 𝓟 (T : Set ℝ)

theorem eventually_atBotT_iff {p : ℝ → Prop} :
    (∀ᶠ t in atBotT T, p t) ↔ ∃ R, ∀ t ∈ T, t ≤ R → p t := by
  rw [atBotT, eventually_inf_principal, eventually_atBot]
  exact ⟨fun ⟨R, h⟩ ↦ ⟨R, fun t ht hR ↦ h t hR ht⟩, fun ⟨R, h⟩ ↦ ⟨R, fun t hR ht ↦ h t ht hR⟩⟩

theorem isRdContinuous_rate (z : ℂ) : T.IsRdContinuous (hilgerRealPart T fun _ ↦ z) :=
  isRdContinuous_hilgerRealPart (isRdContinuous_const T z)

/-- The points of an interval contained in `T`, except its right endpoint, are right-dense. -/
theorem sigma_eq_of_Icc {a b : ℝ} (h : Icc a b ⊆ (T : Set ℝ)) {u : ℝ} (hu : u ∈ Ico a b) :
    T.σ u = u := by
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (T.le_sigma u)
  have h1 : min (u + ε / 2) b ∈ T :=
    h ⟨le_min (by linarith [hu.1]) (hu.1.trans hu.2.le), min_le_right _ _⟩
  have h2 := T.sigma_le_of_lt h1 (lt_min (by linarith) hu.2)
  linarith [min_le_left (u + ε / 2) b]

/-- The integral of the growth rate over an interval contained in `T`. -/
theorem integral_rate_dense (z : ℂ) {a b : ℝ} (hab : a ≤ b) (h : Icc a b ⊆ (T : Set ℝ)) :
    T.deltaIntegral (hilgerRealPart T fun _ ↦ z) a b = (b - a) * z.re := by
  have hσ : ∀ u ∈ Ico a b, T.σ u = u := fun u hu ↦ sigma_eq_of_Icc h hu
  rw [T.deltaIntegral_of_le _ hab]
  have h1 : ∫ v in Ico a b, hilgerRealPart T (fun _ ↦ z) v ∂T.deltaMeasure =
      ∫ _ in Ico a b, z.re ∂T.deltaMeasure := by
    refine setIntegral_congr_fun measurableSet_Ico fun v hv ↦ ?_
    have : T.μ v = 0 := (T.mu_eq_zero_iff v).2 (hσ v hv)
    simp [hilgerRealPart, this]
  rw [h1, ← T.deltaIntegral_of_le _ hab, T.deltaIntegral_const (h ⟨le_rfl, hab⟩)
    (h ⟨hab, le_rfl⟩), smul_eq_mul]

section Reflected

variable (D : Decomposition (reflect T))

theorem neg_mem (n : ℕ) : -D.t n ∈ T := D.mem n

theorem sigma_neg {n : ℕ} (h : D.star n = false) : T.σ (-D.t (n + 1)) = -D.t n := by
  have hlt : -D.t (n + 1) < -D.t n := neg_lt_neg (D.lt_succ n)
  refine (T.sigma_le_of_lt (neg_mem D n) hlt).antisymm (not_lt.1 fun h1 ↦ ?_)
  have h2 : T.σ (-D.t (n + 1)) ∈ T := T.sigma_mem (neg_mem D _)
  have h3 : -T.σ (-D.t (n + 1)) ∈ reflect T := by rwa [mem_reflect, neg_neg]
  refine (reflect T).not_mem_of_lt_of_lt_sigma (t := D.t n) (by linarith) ?_ h3
  rw [D.jump n h]
  have h4 : -D.t (n + 1) < T.σ (-D.t (n + 1)) :=
    (T.le_sigma _).lt_of_ne fun h5 ↦ by
      have : D.t n < D.t (n + 1) := D.lt_succ n
      obtain h6 := T.sigma_eq_sInf ⟨_, neg_mem D n, hlt⟩
      have h7 : IsClosed ((T : Set ℝ) ∩ Ici (-D.t (n + 1) + (D.t (n + 1) - D.t n) / 2)) :=
        T.isClosed.inter isClosed_Ici
      have h8 : {s | s ∈ T ∧ -D.t (n + 1) < s} ⊆
          (T : Set ℝ) ∩ Ici (-D.t (n + 1) + (D.t (n + 1) - D.t n) / 2) := by
        rintro s ⟨hs, hs2⟩
        refine ⟨hs, mem_Ici.2 (not_lt.1 fun hs3 ↦ ?_)⟩
        refine (reflect T).not_mem_of_lt_of_lt_sigma (t := D.t n) (x := -s) (by linarith) ?_
          (by rwa [mem_reflect, neg_neg])
        rw [D.jump n h]; linarith
      have h9 := h7.closure_subset_iff.2 h8 (csInf_mem_closure ⟨_, neg_mem D n, hlt⟩
        ⟨-D.t (n + 1), fun s hs ↦ hs.2.le⟩)
      have h10 : -D.t (n + 1) + (D.t (n + 1) - D.t n) / 2 ≤ T.σ (-D.t (n + 1)) := by
        rw [h6]; exact h9.2
      linarith
  linarith

theorem mu_neg {n : ℕ} (h : D.star n = false) : T.μ (-D.t (n + 1)) = D.s n := by
  rw [TimeScale.μ, sigma_neg D h, Decomposition.s]; ring

/-- The graininess at a point of `T⁻` other than `0`. -/
theorem mu_of_neg (h0 : D.t 0 = 0) {t : ℝ} (ht : t ∈ T) (h1 : t < 0) :
    T.μ t = 0 ∨ ∃ n, D.star n = false ∧ T.μ t = D.s n := by
  obtain ⟨n, h2, h3⟩ := D.exists_block (u := -t) (by linarith)
  have hsub : ∀ k, D.star k = true → Icc (-D.t (k + 1)) (-D.t k) ⊆ (T : Set ℝ) :=
    fun k hk x hx ↦ by
      have := D.interval k hk (show -x ∈ _ from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      simpa [mem_reflect] using this
  rcases h2.eq_or_lt with h2 | h2
  · obtain _ | k := n
    · linarith
    · obtain rfl : t = -D.t (k + 1) := by linarith
      cases hs : D.star k
      · exact Or.inr ⟨k, hs, mu_neg D hs⟩
      · exact Or.inl ((T.mu_eq_zero_iff _).2
          (sigma_eq_of_Icc (hsub k hs) ⟨le_rfl, neg_lt_neg (D.lt_succ k)⟩))
  · cases hs : D.star n
    · have := D.eq_of_jump hs (show -t ∈ reflect T by rwa [mem_reflect, neg_neg]) h2.le h3
      linarith
    · exact Or.inl ((T.mu_eq_zero_iff _).2
        (sigma_eq_of_Icc (hsub n hs) ⟨by linarith, by linarith⟩))

/-- `z` is regressive if `1 + s z ≠ 0` for all jumps `s` of `T⁺` and of `T⁻`. -/
theorem isRegressive_of_jumps (D' : Decomposition T) (h0 : D.t 0 = 0) (h0' : D'.t 0 = 0) {z : ℂ}
    (h : ∀ n, D.star n = false → 1 + (D.s n : ℂ) * z ≠ 0)
    (h' : ∀ n, D'.star n = false → 1 + (D'.s n : ℂ) * z ≠ 0) : T.IsRegressive (fun _ ↦ z) := by
  rw [isRegressive_const_iff]
  intro t ht
  have ht := T.kappa_subset ht
  rw [Complex.real_smul]
  rcases le_or_gt 0 t with h1 | h1
  · obtain ⟨n, h2, h3⟩ := D'.exists_block (h0'.trans_le h1)
    cases hs : D'.star n
    · obtain rfl := D'.eq_of_jump hs ht h2 h3
      rw [D'.mu_jump hs]; exact h' n hs
    · rw [(T.mu_eq_zero_iff t).2 (D'.sigma_dense hs h2 h3)]; simp
  · rcases mu_of_neg D h0 ht h1 with h2 | ⟨n, hn, h2⟩
    · rw [h2]; simp
    · rw [h2]; exact h n hn

/-- The integral over one maximal interval of `T⁻`. -/
theorem integral_block_neg (z : ℂ) (n : ℕ) :
    T.deltaIntegral (hilgerRealPart T fun _ ↦ z) (-D.t (n + 1)) (-D.t n) = weight z (D.g n) := by
  cases h : D.star n
  · have h1 := T.deltaIntegral_sigma (f := hilgerRealPart T fun _ ↦ z) (neg_mem D (n + 1))
    rw [sigma_neg D h] at h1
    have h2 := mu_neg D h
    rw [h1, h2, Decomposition.g, h, weight_false, hilgerRealPart, h2,
      logRate_of_ne_zero (D.s_pos n).ne', smul_eq_mul, mul_div_cancel₀ _ (D.s_pos n).ne']
  · rw [integral_rate_dense z (neg_le_neg (D.lt_succ n).le) fun x hx ↦ ?_, Decomposition.g, h,
      weight_true, Decomposition.s]
    · ring
    · have := D.interval n h (show -x ∈ _ from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      simpa [mem_reflect] using this

theorem integral_eq_sum_neg (z : ℂ) (n : ℕ) :
    T.deltaIntegral (hilgerRealPart T fun _ ↦ z) (-D.t n) (-D.t 0) =
      ∑ i ∈ Finset.range n, weight z (D.g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← integral_block_neg D z n, add_comm (T.deltaIntegral _ _ _),
      T.deltaIntegral_add_adjacent (isRdContinuous_rate z) (neg_mem D _) (neg_mem D _)
        (neg_mem D _)]

theorem gapIntegral_neg_eq_sum (c : ℝ) (z : ℂ) (n : ℕ) :
    gapIntegral T c z (-D.t n) (-D.t 0) = ∑ i ∈ Finset.range n, gapWeight c z (D.g i) := by
  simp only [gapIntegral, integral_eq_sum_neg, gapWeight, Finset.sum_sub_distrib]

/-- It suffices to test the averages at the endpoints of maximal intervals. -/
theorem le_gapIntegral_neg (c : ℝ) (z : ℂ) {α : ℝ} {N : ℕ}
    (h : ∀ n ≥ N, α * (D.t n - D.t 0) ≤ ∑ i ∈ Finset.range n, gapWeight c z (D.g i)) {u : ℝ}
    (hu : u ∈ T) (hN : u ≤ -D.t N) : α * (-D.t 0 - u) ≤ gapIntegral T c z u (-D.t 0) := by
  obtain ⟨n, h1, h2⟩ := D.exists_block (u := -u)
    ((D.strictMono.monotone N.zero_le).trans (by linarith))
  have hn : N ≤ n := by
    by_contra hlt
    have := D.strictMono.monotone (show n + 1 ≤ N by omega)
    linarith
  have hA := h n hn
  have hB := h (n + 1) (by omega)
  rw [Finset.sum_range_succ] at hB
  rw [← gapIntegral_neg_eq_sum D] at hA hB
  have hadd : gapIntegral T c z u (-D.t 0) =
      gapIntegral T c z u (-D.t n) + gapIntegral T c z (-D.t n) (-D.t 0) := by
    simp only [gapIntegral]
    rw [← T.deltaIntegral_add_adjacent (isRdContinuous_rate _) hu (neg_mem D n) (neg_mem D 0),
      ← T.deltaIntegral_add_adjacent (isRdContinuous_rate z) hu (neg_mem D n) (neg_mem D 0)]
    ring
  cases hs : D.star n
  · have h3 : -u = D.t n := D.eq_of_jump hs (by rwa [mem_reflect, neg_neg]) h1 h2
    rw [show u = -D.t n by linarith]; linarith
  · rw [hadd]
    have hsub : Icc u (-D.t n) ⊆ (T : Set ℝ) := fun x hx ↦ by
      have := D.interval n hs (show -x ∈ _ from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      simpa [mem_reflect] using this
    have e1 : gapIntegral T c z u (-D.t n) = (-D.t n - u) * (c - z.re) := by
      simp only [gapIntegral, integral_rate_dense _ (show u ≤ -D.t n by linarith) hsub,
        Complex.ofReal_re]
      ring
    have e2 : gapWeight c z (D.g n) = (D.t (n + 1) - D.t n) * (c - z.re) := by
      simp only [gapWeight, Decomposition.g, hs, weight_true, Decomposition.s, Complex.ofReal_re]
      ring
    rw [e1]
    rw [e2] at hB
    rcases le_total (c - z.re - α) 0 with hc | hc <;> nlinarith

theorem gapIntegral_symm (T : TimeScale) (c : ℝ) (z : ℂ) (a b : ℝ) :
    gapIntegral T c z a b = -gapIntegral T c z b a := by
  simp only [gapIntegral]
  rw [T.deltaIntegral_symm (f := hilgerRealPart T fun _ ↦ (c : ℂ)) a b,
    T.deltaIntegral_symm (f := hilgerRealPart T fun _ ↦ z) a b]; ring

/-- For `t < 0` the average (2.1) is `(1/|t|)` times the integral over `[t, 0]`. -/
theorem le_gap_iff (c : ℝ) (z : ℂ) {t α : ℝ} (ht : t < 0) :
    α ≤ gap T c z t ↔ α * -t ≤ gapIntegral T c z t 0 := by
  rw [gap_eq, gapIntegral_symm, show t⁻¹ * -gapIntegral T c z t 0 = gapIntegral T c z t 0 / -t by
    rw [div_neg, div_eq_inv_mul]; ring, le_div_iff₀ (by linarith)]

/-- The averages (2.1) over `T⁻` are eventually above a positive constant iff they are along the
endpoints of maximal intervals. -/
theorem gap_neg_iff_sum (h0 : D.t 0 = 0) (c : ℝ) (z : ℂ) :
    (∃ α > 0, ∀ᶠ t in atBotT T, α ≤ gap T c z t) ↔
      ∃ α > 0, ∀ᶠ n in atTop, ∑ i ∈ Finset.range n, -gapWeight c z (D.g i) ≤ -α * D.t n := by
  have e0 : ∀ n, gapIntegral T c z (-D.t n) 0 = ∑ i ∈ Finset.range n, gapWeight c z (D.g i) :=
    fun n ↦ by rw [← gapIntegral_neg_eq_sum D, h0, neg_zero]
  simp only [Finset.sum_neg_distrib, neg_mul, neg_le_neg_iff]
  constructor
  · rintro ⟨α, hα, h⟩
    obtain ⟨R, hR⟩ := eventually_atBotT_iff.1 h
    refine ⟨α, hα, ?_⟩
    filter_upwards [D.tendsto.eventually_ge_atTop (-R), D.tendsto.eventually_gt_atTop 0]
      with n h1 h2
    have h3 := (le_gap_iff c z (by linarith)).1 (hR _ (neg_mem D n) (by linarith))
    rwa [neg_neg, e0] at h3
  · rintro ⟨α, hα, h⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine ⟨α, hα, eventually_atBotT_iff.2 ⟨min (-D.t N) (-1), fun u hu hR ↦ ?_⟩⟩
    have h1 := le_gapIntegral_neg D c z (α := α) (fun n hn ↦ by rw [h0, sub_zero]; exact hN n hn)
      hu (hR.trans (min_le_left _ _))
    have h2 : u ≤ -1 := hR.trans (min_le_right _ _)
    rw [h0] at h1
    rw [le_gap_iff c z (by linarith)]
    simpa using h1

end Reflected

/-! ### The region (4.3) -/

/-- The `z` for which the averages over `T⁻` are eventually above a positive constant. -/
def convRegionNeg (T : TimeScale) (c : ℝ) : Set ℂ :=
  {z | T.IsRegressive (fun _ ↦ z) ∧ ∃ α > 0, ∀ᶠ t in atBotT T, α ≤ gap T c z t}

theorem mem_convRegionNeg {c : ℝ} {z : ℂ} : z ∈ convRegionNeg T c ↔
    T.IsRegressive (fun _ ↦ z) ∧ ∃ α > 0, ∀ᶠ t in atBotT T, α ≤ gap T c z t := Iff.rfl

variable {ι : Type*} [Fintype ι] {m : ι → ℝ × Bool} {l : ℕ → ι}

/-- The solution set of (4.3) for the frequency (or weight) vector `v`. -/
def componentNeg (m : ι → ℝ × Bool) (v : ι → ℝ) (c : ℝ) : Set ℂ :=
  {z | growth m v z < growth m v c}

theorem componentNeg_smul (m : ι → ℝ × Bool) (v : ι → ℝ) {K : ℝ} (hK : 0 < K) (c : ℝ) :
    componentNeg m (fun k ↦ K * v k) c = componentNeg m v c := by
  ext z
  simp only [componentNeg, mem_ofPred_eq, growth_smul]
  exact Real.rpow_lt_rpow_iff (growth_nonneg _ _ _) (growth_nonneg _ _ _) hK

/-- (4.3) in logarithmic form. -/
theorem mem_componentNeg_iff {c : ℝ} (hc : AsympRegressive m c) {z : ℂ} (hz : AsympRegressive m z)
    (v : ι → ℝ) : z ∈ componentNeg m v c ↔ pair (fun k ↦ -gapWeight c z (m k)) v < 0 := by
  have h : pair (fun k ↦ -gapWeight c z (m k)) v = -pair (fun k ↦ gapWeight c z (m k)) v := by
    simp [pair]
  rw [h, neg_lt_zero, ← not_le, ← growth_le_iff hc hz, not_le]; rfl

section

variable (D : Decomposition (reflect T))

/-- At a regressive `z` that equals `-1/m_k` the averages over `T⁻` are eventually above a positive
constant: there `e_z` grows faster than every exponential. -/
theorem mem_convRegionNeg_of_zero [DecidableEq ι] (h0 : D.t 0 = 0) (h : Labelling D.g m l) {c : ℝ}
    (hc : 0 ≤ c) {z : ℂ} (hreg : T.IsRegressive (fun _ ↦ z)) {k : ι} (hk : (m k).2 = false)
    (hz : 1 + ((m k).1 : ℂ) * z = 0) (hfreq : ∃ δ > 0, ∀ᶠ n in atTop, δ ≤ cfreq l n k) :
    z ∈ convRegionNeg T c := by
  refine ⟨hreg, (gap_neg_iff_sum D h0 c z).2 ?_⟩
  rcases (D.mem_S_iff z).1 (mem_S_of_zero D h hk hz hfreq) with h1 | ⟨α, hα, h1⟩
  · obtain ⟨n, h2, h3⟩ := h1.exists
    rw [← mu_neg D h2] at h3
    exact absurd h3 (BPCh3.one_add_mu_mul_ne_zero_of_isRegressive hreg (neg_mem D _))
  · refine ⟨α, hα, h1.mono fun n hn ↦ ?_⟩
    have h2 : 0 ≤ ∑ i ∈ Finset.range n, weight c (D.g i) :=
      Finset.sum_nonneg fun i _ ↦ weight_ofReal_nonneg hc (D.s_pos i).le
    simp only [gapWeight, neg_sub, Finset.sum_sub_distrib]
    rw [h0, sub_zero] at hn
    linarith

theorem gap_neg_iff_functional [DecidableEq ι] (h0 : D.t 0 = 0) (h : Labelling D.g m l)
    (hm : ∀ k, 0 < (m k).1) {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : AsympRegressive m z) :
    (∃ α > 0, ∀ᶠ t in atBotT T, α ≤ gap T c z t) ↔
      ∃ α > 0, ∀ᶠ n in atTop, pair (fun k ↦ -gapWeight c z (m k)) (cfreq l n) ≤ -α := by
  have : Nonempty ι := ⟨l 0⟩
  rw [gap_neg_iff_sum D h0, sum_iff_functional D h0 h hm (F := fun g ↦ -gapWeight c z g)
    fun k ↦ (continuousAt_gapWeight (asympRegressive_ofReal hc hm) hz k).neg]

theorem mem_componentNeg_of_zero {c : ℝ} (hc : AsympRegressive m c) {z : ℂ} {v : ι → ℝ} {k : ι}
    (hk : (m k).2 = false) (hz : 1 + ((m k).1 : ℂ) * z = 0) (hv : v k ≠ 0) :
    z ∈ componentNeg m v c := not_le.1 (not_mem_component_of_zero hc hk hz hv)

/-- **Section 4, inequality (4.3), corrected.** The region for `T⁻` is the intersection of the
solution sets of (4.3) over all limiting vectors of coupled relative frequencies, among the
regressive `z`. -/
theorem section_4_iInter [DecidableEq ι] (h0 : D.t 0 = 0) (h : Labelling D.g m l)
    (hm : ∀ k, 0 < (m k).1) (hpos : ∀ v ∈ limitVectors l, ∀ k, 0 < v k) {c : ℝ} (hc : 0 ≤ c) :
    convRegionNeg T c =
      {z | T.IsRegressive (fun _ ↦ z)} ∩ ⋂ v ∈ limitVectors l, componentNeg m v c := by
  have hc' := asympRegressive_ofReal hc hm
  ext z
  rw [mem_inter_iff, mem_iInter₂]
  by_cases hz : AsympRegressive m z
  · rw [mem_convRegionNeg, gap_neg_iff_functional D h0 h hm hc hz, eventually_neg_iff]
    exact and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ (mem_componentNeg_iff hc' hz v).symm
  · obtain ⟨k, hk, hz⟩ := exists_zero_of_not hz
    exact ⟨fun h1 ↦ ⟨h1.1, fun v hv ↦ mem_componentNeg_of_zero hc' hk hz (hpos v hv k).ne'⟩,
      fun h1 ↦ mem_convRegionNeg_of_zero D h0 h hc h1.1 hk hz
        ((eventually_pos_iff l k).2 fun v hv ↦ hpos v hv k)⟩

/-- **Section 4, with one region for each ergodic component of `T⁻`.** -/
theorem section_4_blocks [DecidableEq ι] (h0 : D.t 0 = 0) (h : Labelling D.g m l)
    (hm : ∀ k, 0 < (m k).1) {p : ℕ} (hp : 0 < p) {P : Fin p → ι → ℝ} (B : Blocks l p P)
    (hpos : ∀ r k, 0 < P r k) {c : ℝ} (hc : 0 ≤ c) :
    convRegionNeg T c = {z | T.IsRegressive (fun _ ↦ z)} ∩ ⋂ r, componentNeg m (P r) c := by
  have hc' := asympRegressive_ofReal hc hm
  ext z
  rw [mem_inter_iff, mem_iInter]
  by_cases hz : AsympRegressive m z
  · rw [mem_convRegionNeg, gap_neg_iff_functional D h0 h hm hc hz, B.eventually_neg_iff hp]
    exact and_congr_right fun _ ↦ forall_congr' fun r ↦ (mem_componentNeg_iff hc' hz _).symm
  · obtain ⟨k, hk, hz⟩ := exists_zero_of_not hz
    have h1 := (B.eventually_neg_iff hp (fun j ↦ if j = k then -1 else 0)).2 fun r ↦ by
      simpa [pair] using hpos r k
    exact ⟨fun h1 ↦ ⟨h1.1, fun r ↦ mem_componentNeg_of_zero hc' hk hz (hpos r k).ne'⟩,
      fun h2 ↦ mem_convRegionNeg_of_zero D h0 h hc h2.1 hk hz (by simpa [pair] using h1)⟩

/-- Labels whose frequencies converge: a single region. -/
theorem section_4_tendsto [DecidableEq ι] (h0 : D.t 0 = 0) (h : Labelling D.g m l)
    (hm : ∀ k, 0 < (m k).1) {v : ι → ℝ} (hv : Tendsto (cfreq l) atTop (𝓝 v))
    (hpos : ∀ k, 0 < v k) {c : ℝ} (hc : 0 ≤ c) :
    convRegionNeg T c = {z | T.IsRegressive (fun _ ↦ z)} ∩ componentNeg m v c := by
  rw [section_4_iInter D h0 h hm (by rw [limitVectors_eq_of_tendsto hv]; rintro _ rfl; exact hpos)
    hc, limitVectors_eq_of_tendsto hv, biInter_singleton]

/-- **Section 4, inequality (4.3), for regular `T⁻`.** -/
theorem section_4_regular {K : ℕ} {S : ℝ × Bool → Set ℕ} {d : ℝ × Bool → ℕ} (h0 : D.t 0 = 0)
    (hreg : RegularData D.g K S d) (hbdd : ∃ C, ∀ n, D.s n ≤ C) [Fintype (asymptotic D.g)]
    (hpos : ∀ m ∈ asymptotic D.g, 0 < m.1) {c : ℝ} (hc : 0 ≤ c) :
    convRegionNeg T c = {z | T.IsRegressive (fun _ ↦ z)} ∩
      componentNeg (Subtype.val : asymptotic D.g → ℝ × Bool) (fun k ↦ (d k : ℝ)) c := by
  classical
  have hbdd' : ∃ C, ∀ n, |(D.g n).1| ≤ C := by
    obtain ⟨C, hC⟩ := hbdd
    exact ⟨C, fun n ↦ (abs_of_pos (D.s_pos n)).le.trans (hC n)⟩
  obtain ⟨l, hl, hlS⟩ := exists_labelling hbdd' hreg.maximal
  have hK : (0 : ℝ) < K := by exact_mod_cast hreg.pos
  have hlim : Tendsto (cfreq l) atTop (𝓝 fun k ↦ (K : ℝ)⁻¹ * d k) := tendsto_pi_nhds.2 fun k ↦ by
    have := hreg.tendsto_freq k.2
    rw [div_eq_inv_mul] at this
    exact tendsto_freq_congr (hlS k).2 (hlS k).1 this
  rw [section_4_tendsto D h0 hl (fun k ↦ hpos _ k.2) hlim
    (fun k ↦ mul_pos (inv_pos.2 hK) (by exact_mod_cast hreg.d_pos k.2)) hc,
    componentNeg_smul _ _ (inv_pos.2 hK)]

end

/-- If `T⁺` and `T⁻` have the same region data and `c⁺ = c⁻`, as for `T = ℝ` and `T = hℤ`, the two
regions are disjoint. -/
theorem section_4_symmetric (m : ι → ℝ × Bool) (v : ι → ℝ) (c : ℝ) :
    component m v c ∩ componentNeg m v c = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ lt_asymm (a := growth m v c) h.1 h.2

/-! ### Absolute convergence -/

/-- `f` is of exponential order `c` on `T⁻`. -/
def ExpOrderNeg (T : TimeScale) (c : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ M, ∀ t ∈ T, t ≤ 0 → ‖f t‖ ≤ M * ‖T.deltaExp (fun _ ↦ (c : ℂ)) t 0‖

/-- `T` is unbounded below and contains `0`. -/
structure Backward (T : TimeScale) : Prop where
  zero_mem : (0 : ℝ) ∈ T
  not_bddBelow : ¬BddBelow (T : Set ℝ)

theorem backward (D : Decomposition (reflect T)) (h0 : D.t 0 = 0) : Backward T where
  zero_mem := by simpa [h0] using neg_mem D 0
  not_bddBelow := fun ⟨b, hb⟩ ↦ by
    obtain ⟨n, hn⟩ := (D.tendsto.eventually_gt_atTop (-b)).exists
    linarith [hb (neg_mem D n)]

theorem norm_exp_eq (h0 : (0 : ℝ) ∈ T) (z : ℂ) {t : ℝ} (ht : t ∈ T) :
    ‖T.deltaExp (fun _ ↦ z) t 0‖ =
      Real.exp (-T.deltaIntegral (hilgerRealPart T fun _ ↦ z) t 0) := by
  rw [norm_deltaExp (isRdContinuous_const T _) ht h0,
    T.deltaIntegral_symm (f := hilgerRealPart T fun _ ↦ z) 0 t, neg_neg]

/-- `|e_c(t, 0)/e_z(t, 0)| = exp (-∫_t^0 …)`. -/
theorem norm_ratio_neg (h0 : (0 : ℝ) ∈ T) (c : ℝ) (z : ℂ) {t : ℝ} (ht : t ∈ T) :
    ‖T.deltaExp (fun _ ↦ (c : ℂ)) t 0‖ / ‖T.deltaExp (fun _ ↦ z) t 0‖ =
      Real.exp (-gapIntegral T c z t 0) := by
  rw [norm_exp_eq h0 _ ht, norm_exp_eq h0 _ ht, ← Real.exp_sub, gapIntegral]
  congr 1; ring

/-- An rd-continuous function with bounded integrals of its norm is integrable on `(-∞, 0)`. -/
theorem integrableOn_Iio_of_bounded (hT : Backward T) {g : ℝ → ℂ} (hg : T.IsRdContinuous g) {I : ℝ}
    (hI : ∀ b ∈ T, b ≤ 0 → ∫ t in Ico b 0, ‖g t‖ ∂T.deltaMeasure ≤ I) :
    IntegrableOn g (Iio 0) T.deltaMeasure := by
  have hex : ∀ n : ℕ, ∃ b ∈ T, b < -(n : ℝ) := fun n ↦ not_bddBelow_iff.1 hT.not_bddBelow _
  choose b hb hbn using hex
  have hb' : Tendsto b atTop atBot :=
    tendsto_atBot_mono (fun n ↦ (hbn n).le)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hr : ∀ n, (T.deltaMeasure.restrict (Iio 0)).restrict (Ico (b n) 0) =
      T.deltaMeasure.restrict (Ico (b n) 0) := fun n ↦
    Measure.restrict_restrict_of_subset Ico_subset_Iio_self
  have hcov : AECover (T.deltaMeasure.restrict (Iio 0)) atTop fun n ↦ Ico (b n) 0 :=
    ⟨by
      filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
      filter_upwards [hb'.eventually_le_atBot t] with n hn using ⟨hn, ht⟩,
      fun _ ↦ measurableSet_Ico⟩
  refine hcov.integrable_of_integral_norm_bounded I (fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · rw [IntegrableOn, hr]; exact hg.integrableOn_Ico (hb n) hT.zero_mem
  · rw [hr]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    exact hI _ (hb n) (by linarith [hbn n])

/-- For `α > 0` the exponential `e_α(t, 0)` is integrable over `T⁻`. -/
theorem integrableOn_exp_neg (hT : Backward T) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t ↦ T.deltaExp (fun _ ↦ (α : ℂ)) t 0) (Iio 0) T.deltaMeasure := by
  have h0 := hT.zero_mem
  have hr := isRegressive_ofReal (T := T) hα.le
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hrd := BPCh3.isRdContinuous_deltaExp hr h0
  refine integrableOn_Iio_of_bounded hT hrd (I := 1 / α) fun b hb hb0 ↦ ?_
  have hpos : T.IsPosRegressive fun _ ↦ α := ⟨isRdContinuous_const T _, fun t _ ↦ by
    have := mul_nonneg (T.mu_nonneg t) hα.le
    linarith⟩
  have hE : ∀ t ∈ T, T.deltaExp (fun _ ↦ (α : ℂ)) t 0 = (T.deltaExpReal (fun _ ↦ α) t 0 : ℝ) :=
    fun t ht ↦ (T.ofReal_deltaExpReal hpos.isRegressive ht h0).symm
  have hEpos : ∀ t ∈ T, 0 < T.deltaExpReal (fun _ ↦ α) t 0 := fun t ht ↦
    T.deltaExpReal_pos hpos ht h0
  have hF : ∀ t ∈ T.kappa, T.HasDeltaDerivAt
      (fun s ↦ 1 / (α : ℂ) * T.deltaExp (fun _ ↦ (α : ℂ)) s 0)
      (T.deltaExp (fun _ ↦ (α : ℂ)) t 0) t := fun t ht ↦ by
    convert (T.hasDeltaDerivAt_deltaExp hr h0 ht.1).const_mul (1 / (α : ℂ)) using 1
    field_simp
  have h1 := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrd hF hb h0
  rw [T.deltaIntegral_of_le _ hb0, T.deltaExp_self, hE b hb] at h1
  have h2 : ∫ t in Ico b 0, T.deltaExp (fun _ ↦ (α : ℂ)) t 0 ∂T.deltaMeasure =
      ((∫ t in Ico b 0, ‖T.deltaExp (fun _ ↦ (α : ℂ)) t 0‖ ∂T.deltaMeasure : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure] with t ht
    rw [hE t ht, Complex.norm_real, Real.norm_of_nonneg (hEpos t ht).le]
  rw [h2] at h1
  have h3 : ∫ t in Ico b 0, ‖T.deltaExp (fun _ ↦ (α : ℂ)) t 0‖ ∂T.deltaMeasure =
      1 / α - 1 / α * T.deltaExpReal (fun _ ↦ α) b 0 := by
    apply Complex.ofReal_injective
    rw [h1]; push_cast; ring
  rw [h3]
  have := hEpos b hb
  have : 0 ≤ 1 / α * T.deltaExpReal (fun _ ↦ α) b 0 := by positivity
  linarith

/-- `exp (α t) ≤ e_α(t, 0)` for `t ≤ 0`. -/
theorem exp_le_norm_deltaExp (h0 : (0 : ℝ) ∈ T) {α : ℝ} (hα : 0 ≤ α) {t : ℝ} (ht : t ∈ T)
    (ht0 : t ≤ 0) : Real.exp (α * t) ≤ ‖T.deltaExp (fun _ ↦ (α : ℂ)) t 0‖ := by
  rw [norm_exp_eq h0 _ ht]
  refine Real.exp_le_exp.2 ?_
  have h1 := T.deltaIntegral_mono (f := hilgerRealPart T fun _ ↦ (α : ℂ)) (g := fun _ ↦ α)
    (isRdContinuous_rate _) (isRdContinuous_const T _) ht h0 ht0 fun u _ ↦ ?_
  · rw [T.deltaIntegral_const ht h0, smul_eq_mul] at h1; linarith
  · have hμ := T.mu_nonneg u
    unfold hilgerRealPart
    rcases hμ.eq_or_lt with h | h
    · rw [← h, logRate_zero, Complex.ofReal_re]
    · have hp := mul_nonneg hμ hα
      have h2 : (1 : ℂ) + (T.μ u : ℂ) * α = ((1 + T.μ u * α : ℝ) : ℂ) := by push_cast; ring
      rw [logRate_of_ne_zero h.ne', h2, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        div_le_iff₀ h]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + T.μ u * α by linarith)]

/-- **Section 4, convergence over `T⁻`.** For bounded graininess, the integral over `T⁻` converges
absolutely at every `z ∈ convRegionNeg T c`, for every rd-continuous `f` of exponential order `c`
on `T⁻`. -/
theorem convergesAbs_neg (hT : Backward T) (hμ : ∃ C, ∀ t ∈ T, t < 0 → T.μ t ≤ C) {c : ℝ}
    (hc : 0 ≤ c) {z : ℂ} (hz : z ∈ convRegionNeg T c) {f : ℝ → ℂ} (hf : T.IsRdContinuous f)
    (hfo : ExpOrderNeg T c f) :
    IntegrableOn (fun t ↦ f t * laplaceKernel T z t) (Iio 0) T.deltaMeasure := by
  have h0 := hT.zero_mem
  obtain ⟨hz, α, hα, hgap⟩ := hz
  obtain ⟨R, hR⟩ := eventually_atBotT_iff.1 hgap
  obtain ⟨M, hM⟩ := hfo
  obtain ⟨C, hC⟩ := hμ
  obtain ⟨b, hb, hbR⟩ := not_bddBelow_iff.1 hT.not_bddBelow (min R 0)
  have hb1 := hbR.le.trans (min_le_left _ _)
  have hb0 := hbR.trans_le (min_le_right _ _)
  have hrd := hf.mul (BPCh3.isRdContinuous_laplaceKernel h0 hz)
  have hfm : AEStronglyMeasurable (fun t ↦ f t * laplaceKernel T z t) T.deltaMeasure :=
    (hrd.measurable_indicator.aestronglyMeasurable).congr
      (T.ae_eq_indicator_deltaMeasure _).symm
  rw [← Iio_union_Ico_eq_Iio hb0.le]
  refine IntegrableOn.union ?_ (hrd.integrableOn_Ico hb h0)
  refine Integrable.mono'
    (g := fun t ↦ |M| * (Real.exp (α * C) * ‖T.deltaExp (fun _ ↦ (α : ℂ)) t 0‖))
    ((((integrableOn_exp_neg hT hα).mono_set (Iio_subset_Iio hb0.le)).norm.const_mul _).const_mul _)
    hfm.restrict ?_
  filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure, ae_restrict_mem measurableSet_Iio]
    with t ht hbt
  have hbt : t < b := hbt
  have hσ := T.sigma_le_of_lt hb hbt
  have hσm := T.sigma_mem ht
  refine (norm_integrand_le h0 hc hz (abs_nonneg M) ht ((hM t ht (by linarith)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg M)
  rw [norm_ratio_neg h0 c z hσm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (exp_le_norm_deltaExp h0 hα.le ht (by linarith)) (Real.exp_pos _).le)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := (le_gap_iff c z (hσ.trans_lt hb0)).1 (hR _ hσm (hσ.trans hb1))
  have h2 := hC t ht (by linarith)
  have h3 := T.add_mu t
  nlinarith

/-- **Section 4, sharpness.** If the averages are frequently below `-ε < 0` as `t → -∞`, the
integral of `e_c(t, 0) e_{⊖z}(σ(t), 0)` over `T⁻` does not converge absolutely. -/
theorem not_convergesAbs_neg (hT : Backward T) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hz : T.IsRegressive (fun _ ↦ z)) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∃ᶠ t in atBotT T, gap T c z t ≤ -ε) :
    ¬IntegrableOn (fun t ↦ T.deltaExp (fun _ ↦ (c : ℂ)) t 0 * laplaceKernel T z t) (Iio 0)
      T.deltaMeasure := by
  intro hint
  have h0 := hT.zero_mem
  have hne : (c : ℂ) - z ≠ 0 := by
    intro h
    obtain ⟨t, ht⟩ := hgap.exists
    rw [← sub_eq_zero.1 h] at ht
    simp only [gap, sub_self] at ht
    linarith
  set I := ∫ t in Iio 0, ‖T.deltaExp (fun _ ↦ (c : ℂ)) t 0 * laplaceKernel T z t‖ ∂T.deltaMeasure
  set N := ‖(1 : ℂ) / (c - z)‖
  have hN : 0 < N := norm_pos_iff.2 (one_div_ne_zero hne)
  have hlim : ∀ᶠ t in atBotT T, (I + N) / N < Real.exp (ε * -t) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (ε * -t)) atBot atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.const_mul_atTop hε)
    exact (h1.eventually_gt_atTop _).filter_mono inf_le_left
  have hneg : ∀ᶠ t in atBotT T, t ∈ T ∧ t < 0 :=
    eventually_atBotT_iff.2 ⟨-1, fun t ht h ↦ ⟨ht, by linarith⟩⟩
  obtain ⟨b, h1, h2, hb, hb0⟩ := (hgap.and_eventually (hlim.and hneg)).exists
  have h3 : ‖T.deltaIntegral (fun t ↦ T.deltaExp (fun _ ↦ (c : ℂ)) t 0 * laplaceKernel T z t) 0 b‖
      ≤ I := by
    rw [T.deltaIntegral_symm _ b 0, norm_neg, T.deltaIntegral_of_le _ hb0.le]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_set (Integrable.norm hint) (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ hx ↦ hx.2))
  rw [deltaIntegral_exp_kernel h0 hc hz hne hb] at h3
  have h4 := (norm_sub_norm_le _ _).trans h3
  rw [norm_mul, norm_div (T.deltaExp _ _ _), norm_ratio_neg h0 c z hb] at h4
  have h5 : gapIntegral T c z b 0 ≤ -ε * -b := by
    by_contra hcon
    have h6 : ¬(-ε + (gapIntegral T c z b 0 + ε * -b) / -b ≤ -ε) := by
      have : 0 < (gapIntegral T c z b 0 + ε * -b) / -b := div_pos (by linarith) (by linarith)
      linarith
    refine h6 (le_trans ((le_gap_iff c z hb0).2 ?_) h1)
    have : -b ≠ 0 := by linarith
    rw [add_mul, div_mul_cancel₀ _ this]; linarith
  have h6 : Real.exp (ε * -b) ≤ Real.exp (-gapIntegral T c z b 0) :=
    Real.exp_le_exp.2 (by linarith)
  have h7 := (div_lt_iff₀ hN).1 (h2.trans_le h6)
  change N * _ - N ≤ I at h4
  linarith

/-- **Section 4, the bilateral transform (4.1).** If `f` is of exponential order `c⁺` on `T⁺` and
`c⁻` on `T⁻`, the bilateral transform converges absolutely on the intersection of the two
regions. -/
theorem section_4_bilateral (hT : Forward T) (hT' : Backward T)
    (hμ : ∃ C, ∀ t ∈ T, t < 0 → T.μ t ≤ C) {c₁ c₂ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) {z : ℂ}
    (hz : z ∈ convRegion T c₁ ∩ convRegionNeg T c₂) {f : ℝ → ℂ} (hf : T.IsRdContinuous f)
    (hf₁ : ExpOrder T c₁ f) (hf₂ : ExpOrderNeg T c₂ f) :
    Integrable (fun t ↦ f t * laplaceKernel T z t) T.deltaMeasure := by
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
  exact (convergesAbs_neg hT' hμ h₂ hz.2 hf hf₂).union
    (convergesAbs_of_gap hT h₁ hz.1.1 hz.1.2 hf hf₁)

end ErgodicLaplace
