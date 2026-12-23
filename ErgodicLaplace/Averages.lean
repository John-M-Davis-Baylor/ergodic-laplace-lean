/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Convergence

/-!
# Section 2: from the integral (2.1) to sums over the extended graininesses

## Main statements

* `integral_gap_eq_sum`: the integral in (2.1) at the endpoints of maximal intervals.
* `gap_iff_sum`: the upper limit in (2.1) is negative iff it is along the endpoints of maximal
  intervals.
* `gap_iff_functional`: the condition in terms of the partial coupled frequencies.
* `equation_2_2_false`: the products (2.2) can have an upper limit below `1` although the averages
  (2.1) tend to `0`. So (2.2) is weaker than (2.1).
-/

open Set Filter Topology

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW
open BPCh3 (IsT0 HasLaplace laplaceKernel)

variable {T : TimeScale}

/-- The summand in (2.1) of an extended graininess: `(c - Re z) s*` or
`log |(1 + s c)/(1 + s z)|`. -/
noncomputable def gapWeight (c : ℝ) (z : ℂ) (g : ℝ × Bool) : ℝ := weight c g - weight z g

/-- The integral in (2.1). -/
noncomputable def gapIntegral (T : TimeScale) (c : ℝ) (z : ℂ) (a b : ℝ) : ℝ :=
  T.deltaIntegral (hilgerRealPart T fun _ ↦ (c : ℂ)) a b -
    T.deltaIntegral (hilgerRealPart T fun _ ↦ z) a b

theorem gap_eq (T : TimeScale) (c : ℝ) (z : ℂ) (t : ℝ) :
    gap T c z t = t⁻¹ * gapIntegral T c z 0 t := by
  simp only [gap, avgGrowth, gapIntegral, sub_zero, mul_sub]

variable (D : Decomposition T)

/-- **Section 2**: the integral in (2.1) up to an endpoint of a maximal interval is a sum over the
extended graininesses. -/
theorem integral_gap_eq_sum (c : ℝ) (z : ℂ) (n : ℕ) :
    gapIntegral T c z (D.t 0) (D.t n) = ∑ i ∈ Finset.range n, gapWeight c z (D.g i) := by
  simp only [gapIntegral, D.integral_eq_sum, gapWeight, Finset.sum_sub_distrib]

/-- It suffices to test (2.1) at the endpoints of maximal intervals. -/
theorem gapIntegral_le (c : ℝ) (z : ℂ) {α : ℝ} {N : ℕ}
    (h : ∀ n ≥ N, ∑ i ∈ Finset.range n, gapWeight c z (D.g i) ≤ -α * (D.t n - D.t 0)) {u : ℝ}
    (hu : u ∈ T) (hN : D.t N ≤ u) : gapIntegral T c z (D.t 0) u ≤ -α * (u - D.t 0) := by
  obtain ⟨n, h1, h2⟩ := D.exists_block ((D.strictMono.monotone N.zero_le).trans hN)
  have hn : N ≤ n := by
    by_contra hlt
    have := D.strictMono.monotone (show n + 1 ≤ N by omega)
    linarith
  have hA := h n hn
  have hB := h (n + 1) (by omega)
  rw [Finset.sum_range_succ] at hB
  rw [← integral_gap_eq_sum D] at hA hB
  have hadd : gapIntegral T c z (D.t 0) u =
      gapIntegral T c z (D.t 0) (D.t n) + gapIntegral T c z (D.t n) u := by
    simp only [gapIntegral]
    rw [← T.deltaIntegral_add_adjacent (Decomposition.isRdContinuous _) (D.mem 0) (D.mem n) hu,
      ← T.deltaIntegral_add_adjacent (Decomposition.isRdContinuous z) (D.mem 0) (D.mem n) hu]
    ring
  cases hs : D.star n
  · rw [D.eq_of_jump hs hu h1 h2]; exact hA
  · rw [hadd]
    have e1 : gapIntegral T c z (D.t n) u = (u - D.t n) * (c - z.re) := by
      simp only [gapIntegral, D.integral_dense _ hs hu h1 h2.le, Complex.ofReal_re]; ring
    have e2 : gapWeight c z (D.g n) = (D.t (n + 1) - D.t n) * (c - z.re) := by
      simp only [gapWeight, Decomposition.g, hs, weight_true, Decomposition.s, Complex.ofReal_re]
      ring
    rw [e1]
    rw [e2] at hB
    rcases le_total (c - z.re + α) 0 with hc | hc <;> nlinarith

/-- **Section 2**: the upper limit in (2.1) is negative iff it is negative along the endpoints of
the maximal intervals. -/
theorem gap_iff_sum (h0 : D.t 0 = 0) (c : ℝ) (z : ℂ) :
    (∃ α > 0, ∀ᶠ t in atTopT T, gap T c z t ≤ -α) ↔
      ∃ α > 0, ∀ᶠ n in atTop, ∑ i ∈ Finset.range n, gapWeight c z (D.g i) ≤ -α * D.t n := by
  constructor
  · rintro ⟨α, hα, h⟩
    obtain ⟨R, hR⟩ := eventually_atTopT_iff.1 h
    refine ⟨α, hα, ?_⟩
    filter_upwards [D.tendsto.eventually_ge_atTop R, D.tendsto.eventually_gt_atTop 0] with n h1 h2
    have h3 := hR _ (D.mem n) h1
    rw [gap_eq, inv_mul_le_iff₀ h2] at h3
    rw [← integral_gap_eq_sum D, h0]
    linarith
  · rintro ⟨α, hα, h⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine ⟨α, hα, eventually_atTopT_iff.2 ⟨max (D.t N) 1, fun u hu hR ↦ ?_⟩⟩
    have h1 := gapIntegral_le D c z (α := α) (fun n hn ↦ by rw [h0, sub_zero]; exact hN n hn) hu
      ((le_max_left _ _).trans hR)
    have h2 : 1 ≤ u := (le_max_right _ _).trans hR
    rw [h0, sub_zero] at h1
    rw [gap_eq, inv_mul_le_iff₀ (by linarith)]
    linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℝ × Bool} {l : ℕ → ι}

omit [Fintype ι] [DecidableEq ι] in
theorem asympRegressive_ofReal {c : ℝ} (hc : 0 ≤ c) (hm : ∀ k, 0 < (m k).1) :
    AsympRegressive m c := fun k _ h ↦ by
  have h1 : (1 : ℝ) + (m k).1 * c = 0 := by exact_mod_cast h
  nlinarith [mul_nonneg (hm k).le hc]

omit [Fintype ι] [DecidableEq ι] in
theorem continuousAt_gapWeight {c : ℝ} (hc : AsympRegressive m c) {z : ℂ}
    (hz : AsympRegressive m z) (k : ι) : ContinuousAt (gapWeight c z) (m k) :=
  (continuousAt_weight (hc k)).sub (continuousAt_weight (hz k))

/-- The averages of a function of the extended graininess are eventually below some `-α < 0` iff the
functional of the limit values is, along the partial coupled frequencies. -/
theorem sum_iff_functional [Nonempty ι] (h0 : D.t 0 = 0) (h : Labelling D.g m l)
    (hm : ∀ k, 0 < (m k).1) {F : ℝ × Bool → ℝ} (hF : ∀ k, ContinuousAt F (m k)) :
    (∃ α > 0, ∀ᶠ n in atTop, ∑ i ∈ Finset.range n, F (D.g i) ≤ -α * D.t n) ↔
      ∃ α > 0, ∀ᶠ n in atTop, pair (fun k ↦ F (m k)) (cfreq l n) ≤ -α := by
  obtain ⟨a, ha, hlen⟩ := exists_length_bound hm l
  set B := ∑ k, |(m k).1|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hW := h.average hF
  have hL := average_length D h
  rw [h0] at hL
  simp only [sub_zero] at hL
  constructor
  · rintro ⟨α, hα, h1⟩
    refine ⟨α * a / 4, by positivity, ?_⟩
    filter_upwards [h1, hlen, eventually_gt_atTop 0,
      hW.eventually_const_lt (show -(α * a / 4) < 0 by linarith [mul_pos hα ha]),
      hL.eventually_const_lt (show -(a / 2) < 0 by linarith)] with n h1 h2 hn h3 h4
    have hn' : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
    have h5 : a / 2 ≤ (n : ℝ)⁻¹ * D.t n := by linarith
    have h6 := mul_le_mul_of_nonneg_left h1 hn'.le
    have h7 : (n : ℝ)⁻¹ * (-α * D.t n) = -α * ((n : ℝ)⁻¹ * D.t n) := by ring
    rw [h7] at h6
    nlinarith
  · rintro ⟨α, hα, h1⟩
    refine ⟨α / (2 * (B + 1)), by positivity, ?_⟩
    filter_upwards [h1, eventually_gt_atTop 0,
      hW.eventually_lt_const (show 0 < α / 2 by linarith),
      hL.eventually_lt_const (show (0 : ℝ) < 1 by linarith)] with n h1 hn h3 h4
    have hn' : (0 : ℝ) < n := by positivity
    have h5 : D.t n ≤ n * (B + 1) := by
      have := pair_le_sum_abs (a := fun k ↦ (m k).1) (cfreq_nonneg l n) (cfreq_le_one l n)
      rw [← inv_mul_le_iff₀ hn']; linarith
    have h6 : ∑ i ∈ Finset.range n, F (D.g i) ≤ n * (-α / 2) := by
      rw [← inv_mul_le_iff₀ hn']; linarith
    calc _ ≤ _ := h6
      _ = -(α / (2 * (B + 1))) * (n * (B + 1)) := by field_simp
      _ ≤ _ := by
        have : 0 < α / (2 * (B + 1)) := by positivity
        nlinarith

/-- The condition (2.1) in terms of the partial coupled frequencies. -/
theorem gap_iff_functional (h0 : D.t 0 = 0) (h : Labelling D.g m l) (hm : ∀ k, 0 < (m k).1)
    {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : AsympRegressive m z) :
    (∃ α > 0, ∀ᶠ t in atTopT T, gap T c z t ≤ -α) ↔
      ∃ α > 0, ∀ᶠ n in atTop, pair (fun k ↦ gapWeight c z (m k)) (cfreq l n) ≤ -α := by
  have : Nonempty ι := ⟨l 0⟩
  rw [gap_iff_sum D h0, sum_iff_functional D h0 h hm
    (continuousAt_gapWeight (asympRegressive_ofReal hc hm) hz)]

/-- The time scale `{0, 2, 3, 4, …}`, with the graininesses `2, 1, 1, 1, …`. -/
noncomputable def T22 : GrainSeq where
  s n := if n = 0 then 2 else 1
  star _ := false
  pos n := by split_ifs <;> norm_num
  tendsto := tendsto_sum_of_le one_pos fun n ↦ by split_ifs <;> norm_num
  maximal _ h := by simp at h

/-- **Equation (2.2) is weaker than (2.1).** Let `T = {0, 2, 3, 4, …}`, `c > 0` and `z = -(c + 2)`.
Then the products in (2.2) are finally equal to `(1 + 2c)/(3 + 2c) < 1`, so `z` satisfies (2.2).
But the averages in (2.1) tend to `0`, so `z` does not satisfy (2.1). -/
theorem equation_2_2_false {c : ℝ} (hc : 0 < c) :
    limsup (fun n ↦ ∏ i ∈ Finset.range n,
      ‖(1 + (T22.D.s i : ℂ) * c) / (1 + (T22.D.s i : ℂ) * (-(c + 2) : ℝ))‖) atTop < 1 ∧
    ¬∃ α > 0, ∀ᶠ t in atTopT T22.T, gap T22.T c ((-(c + 2) : ℝ) : ℂ) t ≤ -α := by
  have hs : ∀ n, T22.D.g n = (if n = 0 then 2 else 1, false) := fun n ↦ T22.D_g n
  have hs' : ∀ n, T22.D.s n = if n = 0 then 2 else 1 := fun n ↦ congrArg Prod.fst (hs n)
  have key : ∀ s : ℝ, ‖(1 + (s : ℂ) * c) / (1 + (s : ℂ) * (-(c + 2) : ℝ))‖ =
      |1 + s * c| / |1 + s * -(c + 2)| := fun s ↦ by
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, ← Complex.norm_real,
      ← norm_div]
    push_cast; rfl
  have k1 : |1 + 1 * c| / |1 + 1 * -(c + 2)| = 1 := by
    rw [show 1 + 1 * -(c + 2) = -(1 + 1 * c) by ring, abs_neg, div_self]
    exact (abs_pos.2 (by linarith)).ne'
  have k2 : |1 + 2 * c| / |1 + 2 * -(c + 2)| = (1 + 2 * c) / (3 + 2 * c) := by
    rw [show 1 + 2 * -(c + 2) = -(3 + 2 * c) by ring, abs_neg, abs_of_pos (by linarith),
      abs_of_pos (by linarith)]
  have hprod : ∀ n, ∏ i ∈ Finset.range (n + 1),
      ‖(1 + (T22.D.s i : ℂ) * c) / (1 + (T22.D.s i : ℂ) * (-(c + 2) : ℝ))‖ =
        (1 + 2 * c) / (3 + 2 * c) := fun n ↦ by
    rw [Finset.prod_range_succ', Finset.prod_eq_one fun i _ ↦ by
      rw [key, hs', ite_eq_right (Nat.succ_ne_zero i), k1], one_mul, key, hs', ite_eq_left rfl, k2]
  constructor
  · have h1 : Tendsto (fun n ↦ ∏ i ∈ Finset.range n,
        ‖(1 + (T22.D.s i : ℂ) * c) / (1 + (T22.D.s i : ℂ) * (-(c + 2) : ℝ))‖) atTop
        (𝓝 ((1 + 2 * c) / (3 + 2 * c))) :=
      (tendsto_add_atTop_iff_nat 1).1 (tendsto_const_nhds.congr fun n ↦ (hprod n).symm)
    rw [h1.limsup_eq, div_lt_one (by linarith)]
    linarith
  · rw [gap_iff_sum T22.D T22.pt_zero]
    rintro ⟨α, hα, h⟩
    have h1 : Tendsto (fun n ↦ -α * T22.D.t n) atTop atBot :=
      T22.D.tendsto.const_mul_atTop_of_neg (by linarith)
    obtain ⟨n, h2, h3, hn⟩ := (h.and ((h1.eventually_lt_atBot
      (Real.log ((1 + 2 * c) / (3 + 2 * c)))).and (eventually_ge_atTop 1))).exists
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h4 : ∀ i, gapWeight c ((-(c + 2) : ℝ) : ℂ) (T22.D.g i) =
        Real.log ‖(1 + (T22.D.s i : ℂ) * c) / (1 + (T22.D.s i : ℂ) * (-(c + 2) : ℝ))‖ := fun i ↦ by
      have hb : (1 : ℂ) + (T22.D.s i : ℂ) * (-(c + 2) : ℝ) ≠ 0 := fun h ↦ by
        have h : 1 + T22.D.s i * -(c + 2) = 0 := by exact_mod_cast h
        rw [hs'] at h; split_ifs at h <;> linarith
      have ha : (1 : ℂ) + (T22.D.s i : ℂ) * c ≠ 0 := fun h ↦ by
        have h : 1 + T22.D.s i * c = 0 := by exact_mod_cast h
        rw [hs'] at h; split_ifs at h <;> linarith
      rw [norm_div, Real.log_div (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb), hs' i, hs i]
      simp [gapWeight, weight]
    rw [Finset.sum_congr rfl fun i _ ↦ h4 i, ← Real.log_prod fun i _ ↦ ?_, hprod] at h2
    · linarith
    · rw [key, hs']
      split_ifs
      · rw [k2]; exact (div_pos (by linarith) (by linarith)).ne'
      · rw [k1]; exact one_ne_zero

end ErgodicLaplace
