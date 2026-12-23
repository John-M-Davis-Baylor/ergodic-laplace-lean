/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Morse
import ErgodicLaplace.Region
import ErgodicPSW.Patterns

/-!
# Section 5: Lemma 5.1

Lemma 5.1 of the paper says that `e_z(t, 0)` is bounded in `z` on the curve `Re_m(z) = c`. If the
time scale contains intervals, the curve is unbounded, and this is false in general: if the first
maximal interval is a jump of size `1`, then `e_z(1, 0) = 1 + z`. What is true is a bound that is a
power of `1 + |z|` times a function of `t`.

## Main statements

* `lemma_5_1_periodic`: for a periodic time scale, `|e_z(t, 0)| ≤ C (1 + |z|) ^ J |e_c(t, 0)|` on the
  curve, where `J` is the number of jumps in a period without its last maximal interval. So
  `J = 0` for `P_{a,b}`, and there the printed bound is correct.
* `lemma_5_1_regular`: for a regular time scale whose intervals finally have exactly their
  asymptotic lengths, `|e_z(t, 0)| ≤ C (1 + |z|) ^ J |e_c'(t, 0)|` for every `c' > c`.
-/

open Set Filter Topology

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW

variable {ι : Type*} [Fintype ι] {m : ι → ℝ × Bool} {l : ℕ → ι} {T : TimeScale}

/-! ### Sums over cycles -/

theorem sum_cycle [DecidableEq ι] {K q : ℕ} {d : ι → ℕ}
    (hc : ∀ k, cycleCount {i | l i = k} K q = d k) (φ : ι → ℝ) :
    ∑ i ∈ Finset.range K, φ (l (q * K + i)) = pair φ fun k ↦ (d k : ℝ) := by
  classical
  have h1 : ∑ i ∈ Finset.range K, φ (l (q * K + i)) = ∑ i ∈ cycle K q, φ (l i) := by
    rw [cycle, Finset.sum_Ico_eq_sum_range]
    congr 2
    rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  rw [h1, ← Finset.sum_fiberwise (cycle K q) l, pair]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hc k, cycleCount, Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2],
    Finset.sum_const, nsmul_eq_mul]
  congr!

/-- Partial sums are bounded if the sums over the cycles are not positive from some cycle on. -/
theorem sum_le_of_cycles {u : ℕ → ℝ} {K Q : ℕ} (hK : 0 < K) {A P : ℝ} (hP : 0 ≤ P)
    (h1 : ∀ n ≤ Q * K, ∑ i ∈ Finset.range n, u i ≤ A)
    (h2 : ∀ q ≥ Q, ∑ i ∈ Finset.range K, u (q * K + i) ≤ 0)
    (h3 : ∀ q ≥ Q, ∀ r < K, ∑ i ∈ Finset.range r, u (q * K + i) ≤ P) (n : ℕ) :
    ∑ i ∈ Finset.range n, u i ≤ A + P := by
  have key : ∀ j, ∑ i ∈ Finset.range ((Q + j) * K), u i ≤ A := by
    intro j
    induction j with
    | zero => exact h1 _ le_rfl
    | succ j ih =>
      rw [← add_assoc, add_mul (Q + j), one_mul, Finset.sum_range_add]
      have := h2 (Q + j) (by omega)
      linarith
  rcases le_total n (Q * K) with hn | hn
  · linarith [h1 n hn]
  · have hq : Q ≤ n / K := (Nat.le_div_iff_mul_le hK).2 hn
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hq
    have e : n = (Q + j) * K + n % K := by
      rw [← hj, mul_comm]; exact (Nat.div_add_mod n K).symm
    rw [e, Finset.sum_range_add]
    have a1 := key j
    have a2 := h3 (Q + j) (by omega) (n % K) (Nat.mod_lt _ hK)
    linarith

/-! ### From sums to the exponential function -/

/-- If `Re z ≤ c`, lower bounds for the integral in (2.1) need only be tested at the endpoints of
maximal intervals. -/
theorem le_gapIntegral (D : Decomposition T) {c : ℝ} {z : ℂ} (hz : z.re ≤ c) {L : ℝ}
    (h : ∀ n, -L ≤ ∑ i ∈ Finset.range n, gapWeight c z (D.g i)) {u : ℝ} (hu : u ∈ T)
    (h0 : D.t 0 ≤ u) : -L ≤ gapIntegral T c z (D.t 0) u := by
  obtain ⟨n, h1, h2⟩ := D.exists_block h0
  have hA := h n
  rw [← integral_gap_eq_sum D] at hA
  cases hs : D.star n
  · rwa [D.eq_of_jump hs hu h1 h2]
  · have e1 : gapIntegral T c z (D.t n) u = (u - D.t n) * (c - z.re) := by
      simp only [gapIntegral, D.integral_dense _ hs hu h1 h2.le, Complex.ofReal_re]; ring
    have hadd : gapIntegral T c z (D.t 0) u =
        gapIntegral T c z (D.t 0) (D.t n) + gapIntegral T c z (D.t n) u := by
      simp only [gapIntegral]
      rw [← T.deltaIntegral_add_adjacent (Decomposition.isRdContinuous _) (D.mem 0) (D.mem n) hu,
        ← T.deltaIntegral_add_adjacent (Decomposition.isRdContinuous z) (D.mem 0) (D.mem n) hu]
      ring
    have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hz)
    linarith

theorem norm_exp_le_of_sum (D : Decomposition T) (h0 : D.t 0 = 0) {c : ℝ} {z : ℂ}
    (hz : z.re ≤ c) {L : ℝ} (h : ∀ n, ∑ i ∈ Finset.range n, -gapWeight c z (D.g i) ≤ L) {t : ℝ}
    (ht : t ∈ T) (ht0 : 0 ≤ t) :
    ‖T.deltaExp (fun _ ↦ z) t 0‖ ≤ Real.exp L * ‖T.deltaExp (fun _ ↦ (c : ℂ)) t 0‖ := by
  have hT0 : (0 : ℝ) ∈ T := h0 ▸ D.mem 0
  have h1 := le_gapIntegral D hz (L := L) (fun n ↦ by
    have := h n; rw [Finset.sum_neg_distrib] at this; linarith) ht (h0.trans_le ht0)
  rw [h0, gapIntegral] at h1
  rw [norm_deltaExp (isRdContinuous_const T _) ht hT0,
    norm_deltaExp (isRdContinuous_const T _) ht hT0, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- The growth over one maximal interval, compared with that for `c`. -/
theorem neg_gapWeight_le {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : z.re ≤ c) (him : z.im ≠ 0)
    {g : ℝ × Bool} {S : ℝ} (hg : 0 < g.1) (hS : g.1 ≤ S) :
    -gapWeight c z g ≤ if g.2 = false then Real.log ((1 + S) * (1 + ‖z‖)) else 0 := by
  obtain ⟨s, b⟩ := g
  dsimp only at hg hS ⊢
  have hw := weight_ofReal_nonneg hc (g := (s, b)) hg.le
  cases b
  · have hne : 1 + (s : ℂ) * z ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h
      simp only [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul,
        Complex.zero_im, zero_add, mul_eq_zero] at this
      exact this.elim hg.ne' him
    have h1 : weight z (s, false) ≤ Real.log ((1 + S) * (1 + ‖z‖)) := by
      rw [weight_false]
      refine Real.log_le_log (norm_pos_iff.2 hne) ?_
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hg.le]
      nlinarith [mul_le_mul_of_nonneg_right hS (norm_nonneg z), norm_nonneg z]
    rw [gapWeight, ite_eq_left rfl]; linarith
  · rw [ite_eq_right (by simp), gapWeight, weight_true, weight_true, Complex.ofReal_re]
    nlinarith

theorem exp_log_pow {S : ℝ} (hS : 0 ≤ S) (z : ℂ) (J : ℕ) :
    Real.exp (J * Real.log ((1 + S) * (1 + ‖z‖))) = (1 + S) ^ J * (1 + ‖z‖) ^ J := by
  have := norm_nonneg z
  rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast, mul_pow]

/-! ### The curve -/

/-- On the curve `Re_m(z) = c`, `z` is regressive for the asymptotic graininesses. -/
theorem asympRegressive_of_growth_eq (hm : ∀ k, 0 < (m k).1) {v : ι → ℝ} (hv : ∀ k, 0 < v k)
    {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : growth m v z = growth m v c) : AsympRegressive m z := by
  by_contra h
  obtain ⟨k, hk, hk'⟩ := exists_zero_of_not h
  have h1 := growth_of_zero hk hk' (hv k).ne'
  have h2 := (log_growth (asympRegressive_ofReal hc hm) v).1
  linarith

/-- The curve does not extend to the right of `c`. -/
theorem re_le_of_growth_le (hm : ∀ k, 0 < (m k).1) {v : ι → ℝ} (hv : ∀ k, 0 < v k)
    [Nonempty (Scattered m)] {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : growth m v z ≤ growth m v c) :
    z.re ≤ c := by
  by_contra! h
  have h1 := profile_lt_of_lt (fun k : Scattered m ↦ hm k) (fun k ↦ hv k)
    (intervalRate_nonneg hm hv) hc h
  have h2 := profile_mono (m := fun k : Scattered m ↦ (m k).1) (A := intervalRate m v)
    (d := fun k ↦ v k) (fun k ↦ hv k) z.re (y := 0) (y' := z.im) (by simp)
  have h3 := h1.trans_le h2
  have h4 := growth_sq (m := m) (v := v) z
  have h5 := growth_sq (m := m) (v := v) (c : ℂ)
  rw [Complex.ofReal_re, Complex.ofReal_im] at h5
  rw [← h4, ← h5] at h3
  exact absurd (pow_le_pow_left₀ (growth_nonneg _ _ _) hz 2) (not_le.2 h3)

/-! ### Periodic time scales -/

/-- **Lemma 5.1, corrected, for periodic time scales.** -/
theorem lemma_5_1_periodic [DecidableEq ι] (D : Decomposition T) (h0 : D.t 0 = 0)
    (hl : ∀ n, D.g n = m (l n)) (hm : ∀ k, 0 < (m k).1) [Nonempty (Scattered m)] {K : ℕ}
    (hK : 0 < K) (hper : ∀ i, l (i + K) = l i) {d : ι → ℕ} (hd : ∀ k, cnt l K k = d k)
    (hpos : ∀ k, 0 < d k) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, growth m (fun k ↦ (d k : ℝ)) z = growth m (fun k ↦ (d k : ℝ)) c →
      z.im ≠ 0 → ∀ t ∈ T, 0 ≤ t → ‖T.deltaExp (fun _ ↦ z) t 0‖ ≤
        C * (1 + ‖z‖) ^ ((Finset.range (K - 1)).filter fun i ↦ (m (l i)).2 = false).card *
          ‖T.deltaExp (fun _ ↦ (c : ℂ)) t 0‖ := by
  have hpos' : ∀ k, (0 : ℝ) < d k := fun k ↦ by exact_mod_cast hpos k
  set S := ∑ k, (m k).1
  have hS : ∀ k, (m k).1 ≤ S := fun k ↦
    Finset.single_le_sum (f := fun k ↦ (m k).1) (fun k _ ↦ (hm k).le) (Finset.mem_univ k)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ (hm k).le
  refine ⟨(1 + S) ^ ((Finset.range (K - 1)).filter fun i ↦ (m (l i)).2 = false).card,
    by positivity, fun z hz him t ht ht0 ↦ ?_⟩
  have hre := re_le_of_growth_le hm hpos' hc hz.le
  rw [← exp_log_pow hS0]
  refine norm_exp_le_of_sum D h0 hre (fun n ↦ ?_) ht ht0
  set L := Real.log ((1 + S) * (1 + ‖z‖))
  have hL : 0 ≤ L := Real.log_nonneg (by nlinarith [norm_nonneg z])
  have hmul : ∀ q i, l (q * K + i) = l i := fun q i ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [add_mul, one_mul, add_right_comm, hper, ih]
  rw [← zero_add ((_ : ℝ) * L)]
  refine sum_le_of_cycles (Q := 0) hK (by positivity)
    (fun n hn ↦ by simp [show n = 0 by omega]) (fun q _ ↦ ?_) (fun q _ r hr ↦ ?_) n
  · simp only [hl]
    rw [sum_cycle (fun k ↦ (cycleCount_of_periodic hper k q).trans (hd k))
      (φ := fun k ↦ -gapWeight c z (m k))]
    have h1 := (log_growth (asympRegressive_of_growth_eq hm hpos' hc hz) fun k ↦ (d k : ℝ)).2
    have h2 := (log_growth (asympRegressive_ofReal hc hm) fun k ↦ (d k : ℝ)).2
    have h3 := pair_gapWeight (m := m) c z fun k ↦ (d k : ℝ)
    have h4 : pair (fun k ↦ -gapWeight c z (m k)) (fun k ↦ (d k : ℝ)) =
        -pair (fun k ↦ gapWeight c z (m k)) fun k ↦ (d k : ℝ) := by
      simp [pair, Finset.sum_neg_distrib]
    rw [h4, h3, ← h1, ← h2, hz, sub_self, neg_zero]
  · simp only [hl, hmul]
    calc _ ≤ ∑ i ∈ Finset.range r, (if (m (l i)).2 = false then L else 0) :=
          Finset.sum_le_sum fun i _ ↦ neg_gapWeight_le hc hre him (hm _) (hS _)
      _ ≤ ∑ i ∈ Finset.range (K - 1), (if (m (l i)).2 = false then L else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
            fun _ _ _ ↦ by split_ifs <;> positivity
      _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-! ### Regular time scales -/

/-- On the curve, `|z| ≤ R |1 + m z|` for every asymptotic graininess `m` of a scattered point. -/
theorem exists_norm_le (hm : ∀ k, 0 < (m k).1) {d : ι → ℕ} (hd : ∀ k, 0 < d k)
    [Nonempty (Scattered m)] {c : ℝ} (hc : 0 ≤ c) : ∃ R, 0 ≤ R ∧ ∀ z : ℂ,
      growth m (fun k ↦ (d k : ℝ)) z = growth m (fun k ↦ (d k : ℝ)) c →
      ∀ k, (m k).2 = false → ‖z‖ ≤ R * ‖1 + ((m k).1 : ℂ) * z‖ := by
  classical
  have hd' : ∀ k, (0 : ℝ) < d k := fun k ↦ by exact_mod_cast hd k
  have key : ∀ k, (m k).2 = false → ∃ R, 0 ≤ R ∧ ∀ z : ℂ,
      growth m (fun k ↦ (d k : ℝ)) z = growth m (fun k ↦ (d k : ℝ)) c →
        ‖z‖ ≤ R * ‖1 + ((m k).1 : ℂ) * z‖ := by
    intro k hk
    -- the points with `|z| ≤ 2/m` form a compact set
    set Z := Metric.closedBall (0 : ℂ) (2 / (m k).1) ∩
      {z : ℂ | growth m (fun k ↦ (d k : ℝ)) z = growth m (fun k ↦ (d k : ℝ)) c}
    have hgc : Continuous (growth m fun k ↦ (d k : ℝ)) := by
      unfold growth
      exact (by fun_prop : Continuous fun z : ℂ ↦
        Real.exp ((∑ k with (m k).2 = true, (d k : ℝ) * (m k).1) * z.re)).mul
        (continuous_finsetProd _ fun i _ ↦
          (by fun_prop : Continuous fun z : ℂ ↦ ‖1 + ((m i).1 : ℂ) * z‖).rpow_const
            fun _ ↦ Or.inr (hd' i).le)
    have hZ : IsCompact Z := (isCompact_closedBall _ _).inter_right
      (isClosed_eq hgc continuous_const)
    have hne : ∀ z ∈ Z, ‖1 + ((m k).1 : ℂ) * z‖ ≠ 0 := fun z hz ↦
      norm_ne_zero_iff.2 (asympRegressive_of_growth_eq hm hd' hc hz.2 k hk)
    obtain ⟨R, hR⟩ := hZ.bddAbove_image (f := fun z : ℂ ↦ ‖z‖ / ‖1 + ((m k).1 : ℂ) * z‖)
      (ContinuousOn.div (by fun_prop) (by fun_prop) hne)
    refine ⟨max R (2 / (m k).1), le_max_of_le_right (div_nonneg zero_le_two (hm k).le),
      fun z hz ↦ ?_⟩
    by_cases hz2 : ‖z‖ ≤ 2 / (m k).1
    · have hzZ : z ∈ Z := ⟨by simpa using hz2, hz⟩
      have h1 : ‖z‖ / ‖1 + ((m k).1 : ℂ) * z‖ ≤ R := hR ⟨z, hzZ, rfl⟩
      have h2 : 0 < ‖1 + ((m k).1 : ℂ) * z‖ := (norm_nonneg _).lt_of_ne' (hne z hzZ)
      rw [div_le_iff₀ h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h2.le)
    · push Not at hz2
      rw [div_lt_iff₀ (hm k)] at hz2
      have h1 : ‖((m k).1 : ℂ) * z‖ - 1 ≤ ‖1 + ((m k).1 : ℂ) * z‖ := by
        have := norm_sub_le (1 + ((m k).1 : ℂ) * z) 1
        rw [add_sub_cancel_left, norm_one] at this
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm k).le] at h1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right R _) (norm_nonneg _))
      rw [div_mul_eq_mul_div, le_div_iff₀ (hm k)]
      linarith
  choose! R hR0 hR using key
  refine ⟨∑ k, |R k|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun z hz k hk ↦ ?_⟩
  refine (hR k hk z hz).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |R k|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))

theorem growth_lt_of_lt (hm : ∀ k, 0 < (m k).1) {v : ι → ℝ} (hv : ∀ k, 0 < v k)
    [Nonempty (Scattered m)] {c c' : ℝ} (hc : 0 ≤ c) (h : c < c') :
    growth m v c < growth m v c' := by
  by_contra! h1
  have := re_le_of_growth_le hm hv hc h1
  rw [Complex.ofReal_re] at this
  linarith

/-- **Lemma 5.1, corrected, for regular time scales.** The intervals must finally have exactly
their asymptotic lengths; for a discrete time scale this is no condition. -/
theorem lemma_5_1_regular [DecidableEq ι] (D : Decomposition T) (h0 : D.t 0 = 0)
    (h : Labelling D.g m l) (hint : ∀ᶠ n in atTop, D.star n = true → D.g n = m (l n))
    (hbdd : ∃ S, ∀ n, D.s n ≤ S) (hm : ∀ k, 0 < (m k).1) [Nonempty (Scattered m)] {K : ℕ}
    (hK : 0 < K) {d : ι → ℕ} (hcnt : ∀ᶠ q in atTop, ∀ k, cycleCount {i | l i = k} K q = d k)
    (hd : ∀ k, 0 < d k) {c c' : ℝ} (hc : 0 ≤ c) (hcc : c < c') :
    ∃ C, 0 ≤ C ∧ ∃ J : ℕ, ∀ z : ℂ,
      growth m (fun k ↦ (d k : ℝ)) z = growth m (fun k ↦ (d k : ℝ)) c → z.im ≠ 0 →
      ∀ t ∈ T, 0 ≤ t → ‖T.deltaExp (fun _ ↦ z) t 0‖ ≤
        C * (1 + ‖z‖) ^ J * ‖T.deltaExp (fun _ ↦ (c' : ℂ)) t 0‖ := by
  have hd' : ∀ k, (0 : ℝ) < d k := fun k ↦ by exact_mod_cast hd k
  have hc' : 0 ≤ c' := hc.trans hcc.le
  obtain ⟨S, hS⟩ := hbdd
  have hS0 : 0 ≤ S := (D.s_pos 0).le.trans (hS 0)
  obtain ⟨R, hR0, hR⟩ := exists_norm_le hm hd hc
  -- the gain in one cycle
  have hrc := asympRegressive_ofReal (m := m) hc hm
  have hrc' := asympRegressive_ofReal (m := m) hc' hm
  have hG := log_growth hrc fun k ↦ (d k : ℝ)
  have hG' := log_growth hrc' fun k ↦ (d k : ℝ)
  set δ := Real.log (growth m (fun k ↦ (d k : ℝ)) c') - Real.log (growth m (fun k ↦ (d k : ℝ)) c)
  have hδ : 0 < δ := sub_pos.2 (Real.log_lt_log hG.1 (growth_lt_of_lt hm hd' hc hcc))
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set ε := δ / (2 * K)
  have hε : 0 < ε := by positivity
  have hw : ∀ᶠ n in atTop, |weight (c' : ℂ) (D.g n) - weight (c' : ℂ) (m (l n))| < ε := by
    have := h.tendsto_sub (F := weight (c' : ℂ)) fun k ↦ continuousAt_weight (hrc' k)
    exact (tendsto_order.1 this.abs).2 ε (by simpa using hε)
  have hev : ∀ᶠ n in atTop, ∀ z : ℂ,
      growth m (fun k ↦ (d k : ℝ)) z = growth m (fun k ↦ (d k : ℝ)) c → z.im ≠ 0 →
        -gapWeight c' z (D.g n) ≤ -gapWeight c' z (m (l n)) + 2 * ε := by
    filter_upwards [hw, hint, h (ε / (R + 1)) (by positivity)] with n h1 h2 h3 z hz him
    have h4 : weight z (D.g n) ≤ weight z (m (l n)) + ε := by
      cases hs : D.star n
      · have hs' : (m (l n)).2 = false := h3.2.symm.trans hs
        have e1 : D.g n = (D.s n, false) := by rw [Decomposition.g, hs]
        have e2 : m (l n) = ((m (l n)).1, false) := by rw [← hs']
        have hne := asympRegressive_of_growth_eq hm hd' hc hz (l n) hs'
        have hne' : 1 + (D.s n : ℂ) * z ≠ 0 := fun h ↦ by
          have := congrArg Complex.im h
          simp only [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul,
            Complex.zero_im, zero_add, mul_eq_zero] at this
          exact this.elim (D.s_pos n).ne' him
        have h5 : |D.s n - (m (l n)).1| < ε / (R + 1) := h3.1
        rw [e1, e2, weight_false, weight_false]
        have hp := norm_pos_iff.2 hne
        have h6 : ‖1 + (D.s n : ℂ) * z‖ ≤ ‖1 + ((m (l n)).1 : ℂ) * z‖ * Real.exp ε := by
          have a1 : 1 + (D.s n : ℂ) * z =
              (1 + ((m (l n)).1 : ℂ) * z) + ((D.s n - (m (l n)).1 : ℝ) : ℂ) * z := by
            push_cast; ring
          have a2 : |D.s n - (m (l n)).1| * ‖z‖ ≤ ‖1 + ((m (l n)).1 : ℂ) * z‖ * ε := by
            calc _ ≤ ε / (R + 1) * (R * ‖1 + ((m (l n)).1 : ℂ) * z‖) :=
                  mul_le_mul h5.le (hR z hz _ hs') (norm_nonneg _) (by positivity)
              _ = ‖1 + ((m (l n)).1 : ℂ) * z‖ * (ε * (R / (R + 1))) := by ring
              _ ≤ ‖1 + ((m (l n)).1 : ℂ) * z‖ * (ε * 1) := by
                  gcongr
                  exact (div_le_one (by positivity)).2 (by linarith)
              _ = _ := by rw [mul_one]
          rw [a1]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          nlinarith [Real.add_one_le_exp ε]
        have h7 := Real.log_le_log (norm_pos_iff.2 hne') h6
        rwa [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at h7
      · rw [h2 hs]; linarith
    have h5 := (abs_lt.1 h1).1
    simp only [gapWeight]
    linarith
  obtain ⟨Q₁, hQ₁⟩ := eventually_atTop.1 hcnt
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  set Q := max Q₁ N
  refine ⟨(1 + S) ^ (Q * K + K), by positivity, Q * K + K, fun z hz him t ht ht0 ↦ ?_⟩
  have hre := (re_le_of_growth_le hm hd' hc hz.le).trans hcc.le
  rw [← exp_log_pow hS0]
  refine norm_exp_le_of_sum D h0 hre (fun n ↦ ?_) ht ht0
  set L := Real.log ((1 + S) * (1 + ‖z‖))
  have hL : 0 ≤ L := Real.log_nonneg (by nlinarith [norm_nonneg z])
  have hle : ∀ i, -gapWeight c' z (D.g i) ≤ L := fun i ↦
    (neg_gapWeight_le hc' hre him (D.s_pos i) (hS i)).trans (by split_ifs <;> linarith)
  rw [Nat.cast_add, add_mul]
  refine sum_le_of_cycles (Q := Q) hK (by positivity) (fun n hn ↦ ?_)
    (fun q hq ↦ ?_) (fun q _ r hr ↦ ?_) n
  · refine (Finset.sum_le_card_nsmul _ _ L fun i _ ↦ hle i).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hL
  · have hqN : N ≤ q := (le_max_right _ _).trans hq
    calc _ ≤ ∑ i ∈ Finset.range K, (-gapWeight c' z (m (l (q * K + i))) + 2 * ε) :=
          Finset.sum_le_sum fun i _ ↦ hN _ (by nlinarith) z hz him
      _ = 0 := by
        rw [Finset.sum_add_distrib, sum_cycle (hQ₁ q ((le_max_left _ _).trans hq))
          (φ := fun k ↦ -gapWeight c' z (m k)), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have h1 := (log_growth (asympRegressive_of_growth_eq hm hd' hc hz) fun k ↦ (d k : ℝ)).2
        have h3 := pair_gapWeight (m := m) c' z fun k ↦ (d k : ℝ)
        have h4 : pair (fun k ↦ -gapWeight c' z (m k)) (fun k ↦ (d k : ℝ)) =
            -pair (fun k ↦ gapWeight c' z (m k)) fun k ↦ (d k : ℝ) := by
          simp [pair, Finset.sum_neg_distrib]
        have h5 : (K : ℝ) * (2 * ε) = δ := by simp only [ε]; field_simp
        rw [h4, h3, ← h1, ← hG'.2, hz, h5]
        simp only [δ]; ring
  · refine (Finset.sum_le_card_nsmul _ _ L fun i _ ↦ hle _).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hL

end ErgodicLaplace
