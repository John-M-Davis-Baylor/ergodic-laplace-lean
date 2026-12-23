/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Averages

/-!
# Sections 1–3: small corrections

## Main statements

* `equation_2_2_corrected`: with the exponent `1 / ∑ s_p` on the products, (2.2) is equivalent to
  (2.1).
* `section_1_3_constant`, `section_1_3_exists`: the constant `K(t₀)` in Section 1.3.
* `visit_time_limsup`: the upper mean visit time is the upper limit along the ends of the runs.
* `visit_time_no_limit`: along these ends the visit times need not converge.
* `rational_weights`: integer weights exist exactly for rational frequencies.
-/

open Set Filter Topology

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW
open BPCh3 (IsT0 HasLaplace laplaceKernel)

variable {T : TimeScale}

/-! ### Equation (2.2) -/

/-- The factor of one extended graininess in (2.2): `e^{(c - x) s*}` or `|(1 + s c)/(1 + s z)|`. -/
noncomputable def factor22 (c : ℝ) (z : ℂ) (g : ℝ × Bool) : ℝ :=
  if g.2 then Real.exp ((-z.re + c) * g.1) else ‖(1 + (g.1 : ℂ) * c) / (1 + (g.1 : ℂ) * z)‖

theorem factor22_eq_exp {c : ℝ} (hc : 0 ≤ c) {z : ℂ} {g : ℝ × Bool} (hg : 0 < g.1)
    (hz : g.2 = false → 1 + (g.1 : ℂ) * z ≠ 0) : factor22 c z g = Real.exp (gapWeight c z g) := by
  obtain ⟨s, b⟩ := g
  cases b
  · have h1 : 1 + (s : ℂ) * (c : ℂ) ≠ 0 := by
      have : (1 : ℝ) + s * c ≠ 0 := by have := mul_nonneg hg.le hc; simp only at this; positivity
      exact_mod_cast this
    have h2 := hz rfl
    simp only [factor22, gapWeight, weight_false, Bool.false_eq_true, ite_false]
    rw [Real.exp_sub, Real.exp_log (norm_pos_iff.2 h1), Real.exp_log (norm_pos_iff.2 h2), norm_div]
  · simp only [factor22, gapWeight, weight_true, ite_true, Complex.ofReal_re]
    congr 1; ring

/-- The expression in the corrected (2.2): the `n`-th product with the exponent `1 / ∑ s_p`. -/
noncomputable def root22 (D : Decomposition T) (c : ℝ) (z : ℂ) (n : ℕ) : ℝ :=
  (∏ i ∈ Finset.range n, factor22 c z (D.g i)) ^ (∑ i ∈ Finset.range n, D.s i)⁻¹

theorem root22_eq (D : Decomposition T) (h0 : D.t 0 = 0) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hz : T.IsRegressive fun _ ↦ z) (n : ℕ) :
    root22 D c z n = Real.exp ((∑ i ∈ Finset.range n, gapWeight c z (D.g i)) * (D.t n)⁻¹) := by
  have h1 : ∀ i, factor22 c z (D.g i) = Real.exp (gapWeight c z (D.g i)) := fun i ↦ by
    refine factor22_eq_exp hc (D.s_pos i) fun hi ↦ ?_
    have h := BPCh3.one_add_mu_mul_ne_zero_of_isRegressive hz (D.mem i)
    rw [D.mu_jump hi] at h
    exact h
  rw [root22, D.sum_s, h0, sub_zero, Finset.prod_congr rfl fun i _ ↦ h1 i, ← Real.exp_sum,
    ← Real.exp_mul]

/-- **Equation (2.2), corrected.** With the exponent `1 / ∑_{p ≤ n} s_p` the upper limit in (2.2)
is less than `1` if and only if the upper limit in (2.1) is negative. The upper limit is taken in
`[0, ∞]`, so nothing has to be assumed about boundedness. -/
theorem equation_2_2_corrected (D : Decomposition T) (h0 : D.t 0 = 0) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hz : T.IsRegressive fun _ ↦ z) :
    limsup (fun n ↦ ENNReal.ofReal (root22 D c z n)) atTop < 1 ↔
      ∃ α > 0, ∀ᶠ t in atTopT T, gap T c z t ≤ -α := by
  rw [gap_iff_sum D h0]
  have hpos : ∀ᶠ n in atTop, 0 < D.t n := D.tendsto.eventually_gt_atTop 0
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := exists_between h
    have hq : q ≠ ⊤ := (h2.trans ENNReal.one_lt_top).ne
    have hev := eventually_lt_of_limsup_lt h1
    have hq0 : 0 < q.toReal := by
      obtain ⟨n, hn⟩ := hev.exists
      exact ENNReal.toReal_pos (zero_le.trans_lt hn).ne' hq
    have hq1 : q.toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal hq ENNReal.one_ne_top).2 h2
      simpa using this
    refine ⟨-Real.log q.toReal, by linarith [Real.log_neg hq0 hq1], ?_⟩
    filter_upwards [hev, hpos] with n hn ht
    have h3 : root22 D c z n < q.toReal := (ENNReal.ofReal_lt_iff_lt_toReal
      (by rw [root22_eq D h0 hc hz]; positivity) hq).1 hn
    rw [root22_eq D h0 hc hz, ← Real.lt_log_iff_exp_lt hq0, ← div_eq_mul_inv, div_lt_iff₀ ht] at h3
    linarith
  · rintro ⟨α, hα, h⟩
    refine lt_of_le_of_lt (limsup_le_of_le (a := ENNReal.ofReal (Real.exp (-α))) (by
      isBoundedDefault) ?_) ?_
    · filter_upwards [h, hpos] with n hn ht
      refine ENNReal.ofReal_le_ofReal ?_
      rw [root22_eq D h0 hc hz, Real.exp_le_exp, ← div_eq_mul_inv, div_le_iff₀ ht]
      exact hn
    · rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
      exact Real.exp_lt_one_iff.2 (by linarith)

/-! ### Section 1.3 -/

/-- **Section 1.3.** If the averages over `[t₀, t]` are at most `-β` for `t ≥ η`, then
`|e_λ(t, t₀)| ≤ K e^{-β (t - t₀)}` for *all* `t ≥ t₀`, where `K` is the maximum of `1` and a bound
of `|e_λ(t, t₀)| e^{β (t - t₀)}` on `[t₀, η]`. -/
theorem section_1_3_constant {l : ℂ} {t₀ η β C : ℝ} (ht₀ : t₀ ∈ T) (hη : t₀ < η)
    (h : ∀ t ∈ T, η ≤ t → avgGrowth T l t₀ t ≤ -β)
    (hC : ∀ t ∈ T, t₀ ≤ t → t ≤ η →
      ‖T.deltaExp (fun _ ↦ l) t t₀‖ * Real.exp (β * (t - t₀)) ≤ C) {t : ℝ} (ht : t ∈ T)
    (htt : t₀ ≤ t) : ‖T.deltaExp (fun _ ↦ l) t t₀‖ ≤ max 1 C * Real.exp (-β * (t - t₀)) := by
  rcases le_or_gt t η with h1 | h1
  · have h2 := hC t ht htt h1
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h2.trans (le_max_right _ _)
  · have h2 := h t ht h1.le
    have h3 : 0 < t - t₀ := by linarith
    rw [avgGrowth, inv_mul_le_iff₀ h3] at h2
    rw [norm_deltaExp (isRdContinuous_const T _) ht ht₀]
    refine (Real.exp_le_exp.2 (h2.trans_eq (by ring : _ = -β * (t - t₀)))).trans ?_
    exact le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)

/-- **Section 1.3**, with the existence of the constant: if the upper limit of the averages is
negative, `|e_λ(t, t₀)| ≤ K(t₀) e^{-β (t - t₀)}` for all `t ≥ t₀`. -/
theorem section_1_3_exists {l : ℂ} (hl : T.IsRegressive fun _ ↦ l) {t₀ β : ℝ} (ht₀ : t₀ ∈ T)
    (h : ∀ᶠ t in atTopT T, avgGrowth T l t₀ t ≤ -β) :
    ∃ K ≥ 1, ∀ t ∈ T, t₀ ≤ t →
      ‖T.deltaExp (fun _ ↦ l) t t₀‖ ≤ K * Real.exp (-β * (t - t₀)) := by
  obtain ⟨R, hR⟩ := eventually_atTopT_iff.1 h
  have hη : t₀ < max R (t₀ + 1) := (lt_add_one t₀).trans_le (le_max_right _ _)
  have hcomp : IsCompact (Icc t₀ (max R (t₀ + 1)) ∩ (T : Set ℝ)) :=
    isCompact_Icc.inter_right T.isClosed
  have hcont : ContinuousOn (fun t ↦ ‖T.deltaExp (fun _ ↦ l) t t₀‖ * Real.exp (β * (t - t₀)))
      (Icc t₀ (max R (t₀ + 1)) ∩ (T : Set ℝ)) :=
    ((T.continuousOn_deltaExp hl ht₀).mono inter_subset_right).norm.mul (by fun_prop)
  obtain ⟨C, hC⟩ := (hcomp.image_of_continuousOn hcont).bddAbove
  exact ⟨max 1 C, le_max_left _ _, fun t ht htt ↦ section_1_3_constant ht₀ hη
    (fun t ht h1 ↦ hR t ht ((le_max_left _ _).trans h1))
    (fun t ht h1 h2 ↦ hC (mem_image_of_mem _ ⟨⟨h1, h2⟩, ht⟩)) ht htt⟩

/-! ### Section 3: mean visit times -/

theorem freq_step {Q : Set ℕ} {n : ℕ} (h : n ∉ Q) : freq Q (n + 1) ≤ freq Q n := by
  classical
  unfold freq
  have h1 : ((Finset.range (n + 1)).filter (· ∈ Q)) = (Finset.range n).filter (· ∈ Q) := by
    rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right h]
  rw [h1]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast; gcongr; linarith

theorem freq_step' {Q : Set ℕ} {n : ℕ} (h : n ∈ Q) : freq Q n ≤ freq Q (n + 1) := by
  classical
  unfold freq
  have h1 : ((Finset.range (n + 1)).filter (· ∈ Q)) =
      insert n ((Finset.range n).filter (· ∈ Q)) := by
    rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left h]
  rw [h1, Finset.card_insert_of_notMem (by simp)]
  have h2 : ((Finset.range n).filter (· ∈ Q)).card ≤ n := by
    simpa using Finset.card_filter_le (Finset.range n) (· ∈ Q)
  have h3 : (((Finset.range n).filter (· ∈ Q)).card : ℝ) ≤ n := by exact_mod_cast h2
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast
    rw [div_le_div_iff₀ this (by linarith)]; nlinarith

/-- `n` terms end with the end of a run of visits: the last term is a visit, the next is not. -/
def IsRunEnd (Q : Set ℕ) (n : ℕ) : Prop := ∃ i, n = i + 1 ∧ i ∈ Q ∧ i + 1 ∉ Q

/-- Every large visit frequency is dominated by one at the end of a run. -/
theorem exists_runEnd {Q : Set ℕ} (hQ : ∃ᶠ i in atTop, i ∉ Q) {e₀ : ℕ} (he : IsRunEnd Q e₀) {n : ℕ}
    (hn : e₀ ≤ n) : ∃ e, IsRunEnd Q e ∧ freq Q n ≤ freq Q e ∧
      (n ≤ e ∨ e ≤ n ∧ ∀ i, e ≤ i → i < n → i ∉ Q) := by
  classical
  induction n, hn using Nat.le_induction with
  | base => exact ⟨e₀, he, le_rfl, Or.inl le_rfl⟩
  | succ n hn ih =>
    by_cases h : n ∈ Q
    · -- go up to the end of the run
      obtain ⟨b, hb1, hb2⟩ := (frequently_atTop.1 hQ) (n + 1)
      have hex : ∃ b, n + 1 ≤ b ∧ b ∉ Q := ⟨b, hb1, hb2⟩
      obtain ⟨h1, h2⟩ := Nat.find_spec hex
      set b' := Nat.find hex
      have hin : ∀ i, n ≤ i → i < b' → i ∈ Q := fun i hi hlt ↦ by
        rcases hi.eq_or_lt with rfl | hi
        · exact h
        · by_contra hq; exact Nat.find_min hex hlt ⟨hi, hq⟩
      have hmono : ∀ j, n + 1 ≤ j → j ≤ b' → freq Q (n + 1) ≤ freq Q j := fun j hj ↦ by
        induction j, hj using Nat.le_induction with
        | base => exact fun _ ↦ le_rfl
        | succ j hj ih' => exact fun hjb ↦ (ih' (by omega)).trans (freq_step' (hin j (by omega)
          (by omega)))
      refine ⟨b', ⟨b' - 1, by omega, hin _ (by omega) (by omega), ?_⟩, hmono b' h1 le_rfl,
        Or.inl h1⟩
      rwa [show b' - 1 + 1 = b' by omega]
    · obtain ⟨e, h1, h2, h3⟩ := ih
      refine ⟨e, h1, (freq_step h).trans h2, ?_⟩
      rcases h3 with h3 | ⟨h3, h4⟩
      · rcases h3.eq_or_lt with rfl | h3
        · exact Or.inr ⟨by omega, fun i hi hi' ↦ by rwa [show i = n by omega]⟩
        · exact Or.inl h3
      · refine Or.inr ⟨by omega, fun i hi hi' ↦ ?_⟩
        rcases (Nat.lt_succ_iff.1 hi').eq_or_lt with rfl | h5
        · exact h
        · exact h4 i hi h5

/-- **Section 3**: the upper mean visit time is the upper limit along the ends `n_q` of the runs. -/
theorem visit_time_limsup {Q : Set ℕ} (hQ : ∃ᶠ i in atTop, i ∉ Q)
    (hE : ∃ᶠ n in atTop, IsRunEnd Q n) :
    limsup (freq Q) atTop = limsup (freq Q) (atTop ⊓ 𝓟 {n | IsRunEnd Q n}) := by
  have h01 : ∀ n, 0 ≤ freq Q n ∧ freq Q n ≤ 1 := fun n ↦ ⟨freq_nonneg Q n, freq_le_one Q n⟩
  have hne : (atTop ⊓ 𝓟 {n | IsRunEnd Q n}).NeBot := by
    rw [← frequently_mem_iff_neBot]; exact hE
  have hb : ∀ f : Filter ℕ, IsBoundedUnder (· ≤ ·) f (freq Q) := fun f ↦
    isBoundedUnder_of ⟨1, fun n ↦ (h01 n).2⟩
  have hc : ∀ f : Filter ℕ, f.NeBot → IsCoboundedUnder (· ≤ ·) f (freq Q) := fun f _ ↦
    (isBoundedUnder_of ⟨0, fun n ↦ (h01 n).1⟩ :
      IsBoundedUnder (· ≥ ·) f (freq Q)).isCoboundedUnder_le
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
    have h1 := eventually_lt_of_limsup_lt ha (hb _)
    rw [eventually_inf_principal] at h1
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    obtain ⟨e₁, he, hrun⟩ := (frequently_atTop.1 hE) N
    refine limsup_le_of_le (hc _ inferInstance) ?_
    filter_upwards [eventually_ge_atTop e₁] with n hn
    obtain ⟨e, h2, h3, h4⟩ := exists_runEnd hQ hrun hn
    refine h3.trans (hN e ?_ h2).le
    rcases h4 with h4 | ⟨h4, h5⟩
    · omega
    · obtain ⟨i, rfl, hi, -⟩ := hrun
      by_contra hlt
      exact h5 i (by omega) (by omega) hi
  · exact limsup_le_limsup_of_le inf_le_left (hc _ hne) (hb _)

/-- A set of visit times: everything in `[2^(2k), 2^(2k+1))`, the odd numbers elsewhere. -/
def altVisits : Set ℕ := {i | Nat.log 2 i % 2 = 0 ∨ i % 2 = 1}

theorem freq_mul (Q : Set ℕ) [DecidablePred (· ∈ Q)] (n : ℕ) :
    freq Q n * n = Nat.count (· ∈ Q) n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold freq
    rw [div_mul_cancel₀ _ this, Nat.count_eq_card_filter_range]
    congr!

open Classical in
theorem count_even_block (k j : ℕ) (hj : j ≤ 2 ^ (2 * k)) :
    Nat.count (· ∈ altVisits) (2 ^ (2 * k) + j) = Nat.count (· ∈ altVisits) (2 ^ (2 * k)) + j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : 2 ^ (2 * k) + j ∈ altVisits := Or.inl (by
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 2 * k) (by omega) (by rw [pow_succ]; omega)]; omega)
    rw [← add_assoc, Nat.count_succ, ih (by omega), ite_eq_left h, add_assoc]

open Classical in
theorem count_odd_block (k j : ℕ) (hj : 2 * j ≤ 2 ^ (2 * k + 1)) :
    Nat.count (· ∈ altVisits) (2 ^ (2 * k + 1) + 2 * j) =
      Nat.count (· ∈ altVisits) (2 ^ (2 * k + 1)) + j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hp : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ]; ring
    have hl : ∀ i < 2, Nat.log 2 (2 ^ (2 * k + 1) + 2 * j + i) = 2 * k + 1 := fun i hi ↦
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ _ (2 * k + 1)]; omega)
    have h0 : 2 ^ (2 * k + 1) + 2 * j ∉ altVisits := by
      have := hl 0 (by omega)
      rw [add_zero] at this
      simp only [altVisits, mem_ofPred_eq, this]; omega
    have h1 : 2 ^ (2 * k + 1) + 2 * j + 1 ∈ altVisits := Or.inr (by omega)
    rw [show 2 ^ (2 * k + 1) + 2 * (j + 1) = 2 ^ (2 * k + 1) + 2 * j + 1 + 1 by ring,
      Nat.count_succ,
      Nat.count_succ, ih (by omega), ite_eq_right h0, ite_eq_left h1]
    omega

/-- **Section 3**: along the ends of the runs the visit times need not converge, so the limit along
`n_q` must be an upper limit. -/
theorem visit_time_no_limit :
    ¬∃ L, Tendsto (freq altVisits) (atTop ⊓ 𝓟 {n | IsRunEnd altVisits n}) (𝓝 L) := by
  classical
  rintro ⟨L, hL⟩
  have hsub : ∀ u : ℕ → ℕ, Tendsto u atTop atTop → (∀ᶠ k in atTop, IsRunEnd altVisits (u k)) →
      Tendsto (fun k ↦ freq altVisits (u k)) atTop (𝓝 L) := fun u h1 h2 ↦
    hL.comp (tendsto_inf.2 ⟨h1, tendsto_principal.2 h2⟩)
  have hpow : ∀ k, 2 ^ (2 * k + 1) = 2 * 4 ^ k ∧ 2 ^ (2 * k) = 4 ^ k := fun k ↦ by
    rw [pow_succ, pow_mul]; norm_num [mul_comm]
  have hge : ∀ k, k < 4 ^ k := fun k ↦ Nat.lt_pow_self (by norm_num)
  have hlog : ∀ k i, 2 * 4 ^ k ≤ i → i < 4 * 4 ^ k → Nat.log 2 i = 2 * k + 1 := fun k i h1 h2 ↦
    Nat.log_eq_of_pow_le_of_lt_pow (by rw [(hpow k).1]; exact h1)
      (by rw [pow_succ, (hpow k).1]; omega)
  -- the ends `2·4^k` and `4·4^k - 2`
  have hu := hsub (fun k ↦ 2 * 4 ^ k)
    (tendsto_atTop_mono (fun k ↦ by have := hge k; simp only [id]; omega) tendsto_id)
    (Eventually.of_forall fun k ↦ ⟨2 * 4 ^ k - 1, by have := hge k; omega,
      Or.inr (by have := hge k; omega), by
      rw [show 2 * 4 ^ k - 1 + 1 = 2 * 4 ^ k by have := hge k; omega]
      simp only [altVisits, mem_ofPred_eq, hlog k _ le_rfl (by have := hge k; omega)]; omega⟩)
  have hv := hsub (fun k ↦ 4 * 4 ^ k - 2)
    (tendsto_atTop_mono (fun k ↦ by have := hge k; simp only [id]; omega) tendsto_id)
    (by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have h4 : 4 ≤ 4 ^ k := by
        calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      refine ⟨4 * 4 ^ k - 3, by omega, Or.inr (by omega), ?_⟩
      rw [show 4 * 4 ^ k - 3 + 1 = 4 * 4 ^ k - 2 by omega]
      simp only [altVisits, mem_ofPred_eq, hlog k _ (by omega) (by omega : 4 * 4 ^ k - 2 < _)]
      omega)
  -- the recurrences
  have e1 : ∀ k, freq altVisits (4 * 4 ^ k - 2) * (4 * 4 ^ k - 2) =
      freq altVisits (2 * 4 ^ k) * (2 * 4 ^ k) + (4 ^ k - 1) := fun k ↦ by
    have h := count_odd_block k (4 ^ k - 1) (by rw [(hpow k).1]; omega)
    rw [(hpow k).1, show 2 * 4 ^ k + 2 * (4 ^ k - 1) = 4 * 4 ^ k - 2 by have := hge k; omega] at h
    have f1 := freq_mul altVisits (4 * 4 ^ k - 2)
    have f2 := freq_mul altVisits (2 * 4 ^ k)
    rw [h] at f1
    rw [Nat.cast_sub (by have := hge k; omega)] at f1
    push_cast [Nat.cast_sub (show 1 ≤ 4 ^ k by have := hge k; omega)] at f1 f2
    linarith
  have e2 : ∀ k, freq altVisits (2 * 4 ^ (k + 1)) * (8 * 4 ^ k) =
      freq altVisits (4 * 4 ^ k - 2) * (4 * 4 ^ k - 2) + 1 + 4 * 4 ^ k := fun k ↦ by
    have h := count_even_block (k + 1) (4 ^ (k + 1)) (by rw [(hpow (k + 1)).2])
    have h' := count_odd_block k (4 ^ k) (by rw [(hpow k).1])
    rw [(hpow (k + 1)).2, ← two_mul] at h
    rw [(hpow k).1, show 2 * 4 ^ k + 2 * 4 ^ k = 4 ^ (k + 1) by rw [pow_succ]; ring] at h'
    have f1 := freq_mul altVisits (2 * 4 ^ (k + 1))
    have f2 := freq_mul altVisits (2 * 4 ^ k)
    have := e1 k
    rw [h, h'] at f1
    push_cast [pow_succ] at f1 f2 ⊢
    linarith
  have h4 : Tendsto (fun k : ℕ ↦ ((4 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have l1 : L * 4 = L * 2 + 1 := by
    have t1 := hv.mul ((tendsto_const_nhds (x := (4 : ℝ))).sub (h4.const_mul 2))
    have t2 := (hu.mul_const 2).add ((tendsto_const_nhds (x := (1 : ℝ))).sub h4)
    rw [mul_zero, sub_zero] at t1
    rw [sub_zero] at t2
    refine tendsto_nhds_unique (t1.congr fun k ↦ ?_) t2
    have := e1 k
    field_simp
    linarith
  have l2 : L * 8 = L * 4 + 4 := by
    have t1 := (hu.comp (tendsto_add_atTop_nat 1)).mul_const 8
    have t2 := ((hv.mul ((tendsto_const_nhds (x := (4 : ℝ))).sub
      (h4.const_mul 2))).add h4).add_const 4
    rw [mul_zero, sub_zero, add_zero] at t2
    refine tendsto_nhds_unique (t1.congr fun k ↦ ?_) t2
    have := e2 k
    simp only [Function.comp_apply]
    field_simp
    linarith
  linarith

/-! ### Section 3.1: integer weights -/

/-- **Section 3.1**: a vector of frequencies is proportional to a vector of positive integers if and
only if the frequencies are rational. -/
theorem rational_weights {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ k, 0 < p k)
    (h1 : ∑ k, p k = 1) :
    (∃ (d : ι → ℕ) (b : ℝ), 0 < b ∧ (∀ k, 0 < d k) ∧ ∀ k, p k = d k / b) ↔
      ∀ k, ∃ q : ℚ, p k = q := by
  constructor
  · rintro ⟨d, b, hb, -, h⟩ k
    have h2 : b = ∑ k, (d k : ℝ) := by
      rw [Finset.sum_congr rfl fun k _ ↦ h k, ← Finset.sum_div, div_eq_one_iff_eq hb.ne'] at h1
      exact h1.symm
    exact ⟨d k / ∑ k, (d k : ℚ), by rw [h k, h2]; push_cast; rfl⟩
  · intro h
    choose q hq using h
    have hq0 : ∀ k, 0 < q k := fun k ↦ by have := hp k; rw [hq k] at this; exact_mod_cast this
    have hN : 0 < ∏ k, (q k).den := Finset.prod_pos fun k _ ↦ (q k).den_pos
    have key : ∀ k, ∃ d : ℕ, 0 < d ∧ q k * (∏ k, (q k).den : ℕ) = d := fun k ↦ by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun k ↦ (q k).den) (Finset.mem_univ k)
      have hnum : 0 < (q k).num := Rat.num_pos.2 (hq0 k)
      have hc0 : 0 < c := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hc; omega
      refine ⟨(q k).num.toNat * c, Nat.mul_pos (by omega) hc0, ?_⟩
      rw [hc]
      push_cast
      rw [← mul_assoc, Rat.mul_den_eq_num]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg hnum.le).symm
    choose d hd hd' using key
    refine ⟨d, (∏ k, (q k).den : ℕ), by exact_mod_cast hN, hd, fun k ↦ ?_⟩
    rw [hq k, eq_div_iff (by exact_mod_cast hN.ne')]
    exact_mod_cast hd' k

end ErgodicLaplace
