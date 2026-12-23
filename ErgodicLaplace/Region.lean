/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Averages

/-!
# Section 3: the region of convergence in terms of coupled relative frequencies

The left-hand side of (3.2) is a quotient `growth m v c / growth m v z`, where
`growth m v z = exp ((∑ v(m*) m*) Re z) ∏ |1 + m z| ^ v(m)`. We state (3.2) as
`growth m v c < growth m v z`, which also makes sense (and is false) at the points `z = -1/m`.

## Main statements

* `section_3_iInter`: the solution set of (2.1) is the **intersection** of the regions (3.2) over
  all limiting vectors of coupled frequencies. The paper prints a union (Lemma 3.1 and the end of
  the section on the ergodic decomposition).
* `section_3_blocks`: the same with finitely many vectors, one for each ergodic component.
* `section_3_regular`: a single region for regular time scales.
* `mem_ROC_of_region`, `growth_le_of_mem_ROC`: the region of convergence contains the solution set
  and is contained in the set given by the non-strict inequalities.
-/

open Set Filter Topology

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW
open BPCh3 (IsT0 HasLaplace laplaceKernel)

variable {ι : Type*} [Fintype ι] {m : ι → ℝ × Bool} {l : ℕ → ι} {T : TimeScale}

/-- The solution set of (2.1), among the `z` for which the transform is defined. -/
def convRegion (T : TimeScale) (c : ℝ) : Set ℂ :=
  {z | T.IsRegressive (fun _ ↦ z) ∧ ∃ α > 0, ∀ᶠ t in atTopT T, gap T c z t ≤ -α}

theorem mem_convRegion {c : ℝ} {z : ℂ} : z ∈ convRegion T c ↔
    T.IsRegressive (fun _ ↦ z) ∧ ∃ α > 0, ∀ᶠ t in atTopT T, gap T c z t ≤ -α := Iff.rfl

/-- `exp ((∑ v(m*) m*) Re z) ∏ |1 + m z| ^ v(m)`. -/
noncomputable def growth (m : ι → ℝ × Bool) (v : ι → ℝ) (z : ℂ) : ℝ :=
  Real.exp ((∑ k with (m k).2 = true, v k * (m k).1) * z.re) *
    ∏ k with (m k).2 = false, ‖1 + ((m k).1 : ℂ) * z‖ ^ v k

/-- The solution set of (3.2) for the frequency (or weight) vector `v`. -/
def component (m : ι → ℝ × Bool) (v : ι → ℝ) (c : ℝ) : Set ℂ :=
  {z | growth m v c < growth m v z}

theorem growth_nonneg (m : ι → ℝ × Bool) (v : ι → ℝ) (z : ℂ) : 0 ≤ growth m v z :=
  mul_nonneg (Real.exp_pos _).le
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

theorem log_growth {z : ℂ} (hz : AsympRegressive m z) (v : ι → ℝ) :
    0 < growth m v z ∧ Real.log (growth m v z) = pair (fun k ↦ weight z (m k)) v := by
  have hpos : ∀ k ∈ Finset.univ.filter (fun k ↦ (m k).2 = false),
      0 < ‖1 + ((m k).1 : ℂ) * z‖ ^ v k := fun k hk ↦
    Real.rpow_pos_of_pos (norm_pos_iff.2 (hz k (Finset.mem_filter.1 hk).2)) _
  have hprod := Finset.prod_pos hpos
  refine ⟨mul_pos (Real.exp_pos _) hprod, ?_⟩
  rw [growth, Real.log_mul (Real.exp_pos _).ne' hprod.ne', Real.log_exp,
    Real.log_prod (fun k hk ↦ (hpos k hk).ne'), pair,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ (m k).2 = true)
      (fun k ↦ v k * weight z (m k)), Finset.sum_mul]
  simp only [Bool.not_eq_true]
  congr 1 <;> refine Finset.sum_congr rfl fun k hk ↦ ?_
  · simp [weight, (Finset.mem_filter.1 hk).2, mul_assoc]
  · simp [weight, (Finset.mem_filter.1 hk).2,
      Real.log_rpow (norm_pos_iff.2 (hz k (Finset.mem_filter.1 hk).2))]

theorem growth_of_zero {z : ℂ} {v : ι → ℝ} {k : ι} (hk : (m k).2 = false)
    (hz : 1 + ((m k).1 : ℂ) * z = 0) (hv : v k ≠ 0) : growth m v z = 0 := by
  rw [growth, Finset.prod_eq_zero (i := k) (by simp [hk])
    (by rw [hz, norm_zero, Real.zero_rpow hv]), mul_zero]

theorem pair_gapWeight (c : ℝ) (z : ℂ) (v : ι → ℝ) : pair (fun k ↦ gapWeight c z (m k)) v =
    pair (fun k ↦ weight c (m k)) v - pair (fun k ↦ weight z (m k)) v := by
  simp only [pair, gapWeight, mul_sub, Finset.sum_sub_distrib]

/-- (3.2) in logarithmic form. -/
theorem mem_component_iff {c : ℝ} (hc : AsympRegressive m c) {z : ℂ} (hz : AsympRegressive m z)
    (v : ι → ℝ) : z ∈ component m v c ↔ pair (fun k ↦ gapWeight c z (m k)) v < 0 := by
  obtain ⟨h1, h2⟩ := log_growth hc v
  obtain ⟨h3, h4⟩ := log_growth hz v
  rw [component, mem_ofPred_eq, ← Real.log_lt_log_iff h1 h3, h2, h4, pair_gapWeight, sub_neg]

theorem growth_le_iff {c : ℝ} (hc : AsympRegressive m c) {z : ℂ} (hz : AsympRegressive m z)
    (v : ι → ℝ) : growth m v c ≤ growth m v z ↔ pair (fun k ↦ gapWeight c z (m k)) v ≤ 0 := by
  obtain ⟨h1, h2⟩ := log_growth hc v
  obtain ⟨h3, h4⟩ := log_growth hz v
  rw [← Real.log_le_log_iff h1 h3, h2, h4, pair_gapWeight, sub_nonpos]

/-- Frequencies may be replaced by proportional weights. -/
theorem growth_smul (m : ι → ℝ × Bool) (v : ι → ℝ) (K : ℝ) (z : ℂ) :
    growth m (fun k ↦ K * v k) z = growth m v z ^ K := by
  have h1 : (∑ k with (m k).2 = true, K * v k * (m k).1) * z.re =
      ((∑ k with (m k).2 = true, v k * (m k).1) * z.re) * K := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [growth, growth, h1, Real.exp_mul, Real.mul_rpow (Real.exp_pos _).le
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.finsetProd_rpow _ _ fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ by rw [mul_comm K, Real.rpow_mul (norm_nonneg _)]

theorem component_smul (m : ι → ℝ × Bool) (v : ι → ℝ) {K : ℝ} (hK : 0 < K) (c : ℝ) :
    component m (fun k ↦ K * v k) c = component m v c := by
  ext z
  simp only [component, mem_ofPred_eq, growth_smul]
  exact Real.rpow_lt_rpow_iff (growth_nonneg _ _ _) (growth_nonneg _ _ _) hK

/-! ### The singular points `z = -1/m` -/

variable (D : Decomposition T)

theorem weight_ofReal_nonneg {c : ℝ} (hc : 0 ≤ c) {g : ℝ × Bool} (hg : 0 ≤ g.1) :
    0 ≤ weight c g := by
  obtain ⟨a, b⟩ := g
  have h1 := mul_nonneg hg hc
  cases b
  · rw [weight_false]
    refine Real.log_nonneg ?_
    have : (1 : ℂ) + (a : ℂ) * (c : ℂ) = ((1 + a * c : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by simp only at h1; linarith)]
    simp only at h1; linarith
  · simpa using h1

/-- At `z = -1/m_k` the averages in (2.1) are eventually larger than a positive constant. -/
theorem gap_large_of_zero [DecidableEq ι] (h0 : D.t 0 = 0) (h : Labelling D.g m l) {c : ℝ}
    (hc : 0 ≤ c) {z : ℂ} (hreg : T.IsRegressive (fun _ ↦ z)) {k : ι} (hk : (m k).2 = false)
    (hz : 1 + ((m k).1 : ℂ) * z = 0) (hfreq : ∃ δ > 0, ∀ᶠ n in atTop, δ ≤ cfreq l n k) :
    ∃ α > 0, ∀ᶠ n in atTop, α * D.t n ≤ ∑ i ∈ Finset.range n, gapWeight c z (D.g i) := by
  have h1 := (D.mem_S_iff z).1 (mem_S_of_zero D h hk hz hfreq)
  rcases h1 with h1 | ⟨α, hα, h1⟩
  · obtain ⟨n, h2, h3⟩ := h1.exists
    rw [← D.mu_jump h2] at h3
    exact absurd h3 (BPCh3.one_add_mu_mul_ne_zero_of_isRegressive hreg (D.mem n))
  · refine ⟨α, hα, h1.mono fun n hn ↦ ?_⟩
    have h2 : 0 ≤ ∑ i ∈ Finset.range n, weight c (D.g i) :=
      Finset.sum_nonneg fun i _ ↦ weight_ofReal_nonneg hc (D.s_pos i).le
    simp only [gapWeight, Finset.sum_sub_distrib]
    rw [h0, sub_zero] at hn
    linarith

theorem not_mem_convRegion_of_zero [DecidableEq ι] (h0 : D.t 0 = 0) (h : Labelling D.g m l)
    {c : ℝ} (hc : 0 ≤ c) {z : ℂ} {k : ι} (hk : (m k).2 = false)
    (hz : 1 + ((m k).1 : ℂ) * z = 0) (hfreq : ∃ δ > 0, ∀ᶠ n in atTop, δ ≤ cfreq l n k) :
    z ∉ convRegion T c := by
  rintro ⟨hreg, hgap⟩
  obtain ⟨α, hα, h1⟩ := gap_large_of_zero D h0 h hc hreg hk hz hfreq
  obtain ⟨β, hβ, h2⟩ := (gap_iff_sum D h0 c z).1 hgap
  obtain ⟨n, h3, h4, h5⟩ := (h1.and (h2.and (D.tendsto.eventually_gt_atTop 0))).exists
  nlinarith

/-! ### The region as an intersection -/

omit [Fintype ι] in
theorem exists_zero_of_not {z : ℂ} (hz : ¬AsympRegressive m z) :
    ∃ k, (m k).2 = false ∧ 1 + ((m k).1 : ℂ) * z = 0 := by
  unfold AsympRegressive at hz
  push Not at hz
  exact hz

theorem not_mem_component_of_zero {c : ℝ} (hc : AsympRegressive m c) {z : ℂ} {v : ι → ℝ} {k : ι}
    (hk : (m k).2 = false) (hz : 1 + ((m k).1 : ℂ) * z = 0) (hv : v k ≠ 0) :
    ¬growth m v c ≤ growth m v z := by
  rw [growth_of_zero hk hz hv, not_le]
  exact (log_growth hc v).1

/-- **Section 3, corrected.** Let every asymptotic extended graininess keep a positive frequency.
Then the solution set of (2.1) is the *intersection*, over all limiting vectors of coupled
relative frequencies, of the solution sets of (3.2). The paper prints a union. -/
theorem section_3_iInter [DecidableEq ι] (h0 : D.t 0 = 0) (h : Labelling D.g m l)
    (hm : ∀ k, 0 < (m k).1) (hpos : ∀ v ∈ limitVectors l, ∀ k, 0 < v k) {c : ℝ} (hc : 0 ≤ c) :
    convRegion T c =
      {z | T.IsRegressive (fun _ ↦ z)} ∩ ⋂ v ∈ limitVectors l, component m v c := by
  have hc' := asympRegressive_ofReal hc hm
  ext z
  rw [mem_inter_iff, mem_iInter₂]
  by_cases hz : AsympRegressive m z
  · rw [mem_convRegion, gap_iff_functional D h0 h hm hc hz, eventually_neg_iff]
    exact and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ (mem_component_iff hc' hz v).symm
  · obtain ⟨k, hk, hz⟩ := exists_zero_of_not hz
    refine iff_of_false (not_mem_convRegion_of_zero D h0 h hc hk hz
      ((eventually_pos_iff l k).2 fun v hv ↦ hpos v hv k)) fun hcon ↦ ?_
    have : Nonempty ι := ⟨k⟩
    obtain ⟨v, hv⟩ := limitVectors_nonempty l
    exact not_mem_component_of_zero hc' hk hz (hpos v hv k).ne' (hcon.2 v hv).le

/-- **Section 3, corrected, with one region for each ergodic component**: if the frequency vectors
at the block ends converge to `P 0, …, P (p-1)`, the solution set of (2.1) is the intersection of
the `p` solution sets of (3.2). -/
theorem section_3_blocks [DecidableEq ι] (h0 : D.t 0 = 0) (h : Labelling D.g m l)
    (hm : ∀ k, 0 < (m k).1) {p : ℕ} (hp : 0 < p) {P : Fin p → ι → ℝ} (B : Blocks l p P)
    (hpos : ∀ r k, 0 < P r k) {c : ℝ} (hc : 0 ≤ c) :
    convRegion T c = {z | T.IsRegressive (fun _ ↦ z)} ∩ ⋂ r, component m (P r) c := by
  have hc' := asympRegressive_ofReal hc hm
  ext z
  rw [mem_inter_iff, mem_iInter]
  by_cases hz : AsympRegressive m z
  · rw [mem_convRegion, gap_iff_functional D h0 h hm hc hz, B.eventually_neg_iff hp]
    exact and_congr_right fun _ ↦ forall_congr' fun r ↦ (mem_component_iff hc' hz _).symm
  · obtain ⟨k, hk, hz⟩ := exists_zero_of_not hz
    have h1 := (B.eventually_neg_iff hp (fun j ↦ if j = k then -1 else 0)).2 fun r ↦ by
      simpa [pair] using hpos r k
    refine iff_of_false (not_mem_convRegion_of_zero D h0 h hc hk hz
      (by simpa [pair] using h1)) fun hcon ↦ ?_
    exact not_mem_component_of_zero hc' hk hz (hpos ⟨0, hp⟩ k).ne' (hcon.2 ⟨0, hp⟩).le

/-- Labels whose frequencies converge: a single region. -/
theorem section_3_tendsto [DecidableEq ι] (h0 : D.t 0 = 0) (h : Labelling D.g m l)
    (hm : ∀ k, 0 < (m k).1) {v : ι → ℝ} (hv : Tendsto (cfreq l) atTop (𝓝 v))
    (hpos : ∀ k, 0 < v k) {c : ℝ} (hc : 0 ≤ c) :
    convRegion T c = {z | T.IsRegressive (fun _ ↦ z)} ∩ component m v c := by
  rw [section_3_iInter D h0 h hm (by rw [limitVectors_eq_of_tendsto hv]; rintro _ rfl; exact hpos)
    hc, limitVectors_eq_of_tendsto hv, biInter_singleton]

/-- **Section 3 for regular time scales**: with `d m` members of the maximal subsequence of `m` in
each cycle, the solution set of (2.1) is the solution set of the single inequality (3.2). -/
theorem section_3_regular {K : ℕ} {S : ℝ × Bool → Set ℕ} {d : ℝ × Bool → ℕ} (h0 : D.t 0 = 0)
    (hreg : RegularData D.g K S d) (hbdd : ∃ C, ∀ n, D.s n ≤ C) [Fintype (asymptotic D.g)]
    (hpos : ∀ m ∈ asymptotic D.g, 0 < m.1) {c : ℝ} (hc : 0 ≤ c) :
    convRegion T c = {z | T.IsRegressive (fun _ ↦ z)} ∩
      component (Subtype.val : asymptotic D.g → ℝ × Bool) (fun k ↦ (d k : ℝ)) c := by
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
  rw [section_3_tendsto D h0 hl (fun k ↦ hpos _ k.2) hlim
    (fun k ↦ mul_pos (inv_pos.2 hK) (by exact_mod_cast hreg.d_pos k.2)) hc,
    component_smul _ _ (inv_pos.2 hK)]

/-! ### The region of convergence itself -/

/-- The region of convergence contains the solution set of (2.1). -/
theorem convRegion_subset_ROC (hT : Forward T) {c : ℝ} (hc : 0 ≤ c) : convRegion T c ⊆ ROC T c :=
  fun _ h ↦ mem_ROC_of_gap hT hc h.1 h.2

/-- The region of convergence satisfies the non-strict inequalities (3.2). So it differs from the
intersection of the regions (3.2) at most at boundary points. -/
theorem growth_le_of_mem_ROC [DecidableEq ι] (hT : Forward T) (h0 : D.t 0 = 0)
    (h : Labelling D.g m l) (hm : ∀ k, 0 < (m k).1)
    (hpos : ∀ v ∈ limitVectors l, ∀ k, 0 < v k) {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : z ∈ ROC T c)
    {v : ι → ℝ} (hv : v ∈ limitVectors l) : growth m v c ≤ growth m v z := by
  have hc' := asympRegressive_ofReal hc hm
  have hsum : ∀ ε > 0, ∀ᶠ n in atTop,
      ∑ i ∈ Finset.range n, gapWeight c z (D.g i) ≤ ε * D.t n := by
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_atTopT_iff.1 (gap_le_of_mem_ROC hT hc hz hε)
    filter_upwards [D.tendsto.eventually_ge_atTop R, D.tendsto.eventually_gt_atTop 0] with n h1 h2
    have h3 := hR _ (D.mem n) h1
    rw [gap_eq, inv_mul_le_iff₀ h2] at h3
    rw [← integral_gap_eq_sum D, h0]
    linarith
  by_cases hz' : AsympRegressive m z
  · rw [growth_le_iff hc' hz']
    refine pair_le_of_limitVectors hv _ fun ε hε ↦ ?_
    set B := ∑ k, |(m k).1|
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hL := average_length D h
    rw [h0] at hL
    simp only [sub_zero] at hL
    filter_upwards [hsum (ε / (2 * (B + 1))) (by positivity), eventually_gt_atTop 0,
      (h.average (continuousAt_gapWeight hc' hz')).eventually_const_lt
        (show -(ε / 2) < 0 by linarith),
      hL.eventually_lt_const (show (0 : ℝ) < 1 by linarith)] with n h1 hn h3 h4
    have hn' : (0 : ℝ) < n := by positivity
    have h5 : D.t n ≤ n * (B + 1) := by
      have := pair_le_sum_abs (a := fun k ↦ (m k).1) (cfreq_nonneg l n) (cfreq_le_one l n)
      rw [← inv_mul_le_iff₀ hn']; linarith
    have h6 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, gapWeight c z (D.g i) ≤ ε / 2 := by
      rw [inv_mul_le_iff₀ hn']
      calc _ ≤ _ := h1
        _ ≤ ε / (2 * (B + 1)) * (n * (B + 1)) := by gcongr
        _ = _ := by field_simp
    linarith
  · obtain ⟨k, hk, hz'⟩ := exists_zero_of_not hz'
    obtain ⟨α, hα, h1⟩ := gap_large_of_zero D h0 h hc hz.1 hk hz'
      ((eventually_pos_iff l k).2 fun v hv ↦ hpos v hv k)
    obtain ⟨n, h2, h3, h4⟩ :=
      (h1.and ((hsum (α / 2) (by positivity)).and (D.tendsto.eventually_gt_atTop 0))).exists
    nlinarith

end ErgodicLaplace
