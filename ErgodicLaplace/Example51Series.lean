/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Series51

/-!
# Example 5.1, last part: the series for the inverse transform

Let `f(t) = 1 + ∑ cₙ(x) e_{pₙ}(t, 0)` be the series of Example 5.1, with the residues `cₙ(x)` of
`F` at the poles `pₙ`. The paper says that `f` is the inverse transform of `F` "for time scales on
which the sum converges". We prove this for `P_{a,b}` if all `pₙ` are regressive.

## Main statements

* `example_5_1_summable`: for `t > 0` the series converges absolutely on `P_{a,b}`.
* `example_5_1_series`: `L{f}(s) = F(s)` for `|x| ≤ 1` and all `s` in the region of convergence
  for `c = 1/a`, and the Laplace integral converges absolutely.
* `example_5_1_terms`, `example_5_1_diverges`: if `0` is right-scattered, as on `hℤ`, the terms of
  the series for `x = 0` tend to infinity at `t = σ(0)`. So the series does not converge there.
-/

open Set Filter Topology MeasureTheory

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW
open BPCh3 (IsT0 HasLaplace laplaceKernel)

/-! ### A sum of integrable functions -/

theorem integrable_of_hasSum {α : Type*} [MeasurableSpace α] {ν : Measure α} {F : ℕ → α → ℂ}
    {f : α → ℂ} (hF : ∀ n, Integrable (F n) ν) (hs : Summable fun n ↦ ∫ x, ‖F n x‖ ∂ν)
    (h : ∀ᵐ x ∂ν, HasSum (fun n ↦ F n x) (f x)) : Integrable f ν := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N x ↦ ∑ n ∈ Finset.range N, F n x)
    (fun N ↦ (integrable_finsetSum _ fun n _ ↦ hF n).1)
    (h.mono fun x hx ↦ hx.tendsto_sum_nat), ?_⟩
  have h1 : ∀ n, ∫⁻ x, ‖F n x‖ₑ ∂ν = ENNReal.ofReal (∫ x, ‖F n x‖ ∂ν) := fun n ↦
    (ofReal_integral_norm_eq_lintegral_eNorm (hF n)).symm
  calc ∫⁻ x, ‖f x‖ₑ ∂ν ≤ ∫⁻ x, ∑' n, ‖F n x‖ₑ ∂ν := by
        refine lintegral_mono_ae (h.mono fun x hx ↦ ?_)
        rw [← hx.tsum_eq]; exact eNorm_tsum_le_tsum_eNorm
    _ = ∑' n, ∫⁻ x, ‖F n x‖ₑ ∂ν := lintegral_tsum fun n ↦ (hF n).1.eNorm
    _ = ENNReal.ofReal (∑' n, ∫ x, ‖F n x‖ ∂ν) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun x ↦ norm_nonneg _) hs]
        exact tsum_congr h1
    _ < ⊤ := ENNReal.ofReal_lt_top

/-! ### The coefficients -/

theorem abs_coeff51_le (x : ℝ) (n : ℕ) : |coeff51 x n| ≤ 2 / omega n := by
  rw [coeff51_eq, abs_mul, abs_neg, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_two, abs_of_pos (omega_pos n)]
  exact mul_le_of_le_one_right (div_nonneg zero_le_two (omega_pos n).le) (Real.abs_cos_le_one _)

/-- `∑ |cₙ(x)| / |pₙ|` converges. -/
theorem summable_coeff_div (x : ℝ) : Summable fun n ↦ |coeff51 x n| * (1 / -pole n) := by
  have hs : Summable fun n : ℕ ↦ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) * 4 :=
    (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left
      2).mul_right 4
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hs
  · have := pole_neg n
    exact mul_nonneg (abs_nonneg _) (one_div_nonneg.2 (by linarith))
  · have h1 : ((n + 1 : ℕ) : ℝ) / 2 ≤ omega n := by
      have : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
      unfold omega; push_cast; nlinarith
    have h2 : 1 ≤ omega n := by
      have := Real.pi_gt_three
      have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
      unfold omega; nlinarith
    have h3 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [pole, neg_neg]
    calc _ ≤ 2 / omega n * (1 / omega n ^ 2) := by gcongr; exact abs_coeff51_le x n
      _ ≤ 2 / 1 * (1 / (((n + 1 : ℕ) : ℝ) / 2) ^ 2) := by gcongr
      _ = _ := by field_simp; norm_num

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

/-! ### The series on `P_{a,b}` -/

/-- Every point of `P_{a,b}` lies in one of the intervals. -/
theorem pab_block {t : ℝ} (ht : t ∈ (pab a b ha hb).T) :
    ∃ j, (pab a b ha hb).D.t (2 * j) ≤ t ∧ t ≤ (pab a b ha hb).D.t (2 * j + 1) := by
  set D := (pab a b ha hb).D
  have h0 : D.t 0 = 0 := grainSeq_zero _
  obtain ⟨n, hn1, hn2⟩ := D.exists_block (h0.trans_le ((isT0_grainSeq _).nonneg t ht))
  obtain ⟨j, rfl | rfl⟩ := n.even_or_odd'
  · exact ⟨j, hn1, hn2.le⟩
  · have h1 := D.eq_of_jump (pab_star_odd ha hb j) ht hn1 hn2
    exact ⟨j, h1 ▸ (D.lt_succ _).le, h1.le⟩

theorem pab_t0 : (pab a b ha hb).D.t (2 * 0) = 0 := grainSeq_zero _

/-- `|e_p| ≤ |e_c|` if this holds for the real parts and for the factors of one period. -/
theorem pab_norm_exp_le {p c : ℂ} (hp : (pab a b ha hb).T.IsRegressive (fun _ ↦ p))
    (hc : (pab a b ha hb).T.IsRegressive (fun _ ↦ c)) (h1 : p.re ≤ c.re)
    (h2 : ‖factorP a b p‖ ≤ ‖factorP a b c‖) {t : ℝ} (ht : t ∈ (pab a b ha hb).T) :
    ‖(pab a b ha hb).T.deltaExp (fun _ ↦ p) t 0‖ ≤
      ‖(pab a b ha hb).T.deltaExp (fun _ ↦ c) t 0‖ := by
  obtain ⟨j, hj1, hj2⟩ := pab_block ha hb ht
  rw [pab_exp ha hb hp j ht hj1 hj2, pab_exp ha hb hc j ht hj1 hj2, norm_mul, norm_mul, norm_pow,
    norm_pow, Complex.norm_exp, Complex.norm_exp, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have := sub_nonneg.2 hj1
  gcongr

/-- The Laplace integral of `e_p` converges absolutely and is `1/(s - p)`, if `|e_p| ≤ |e_c|`. -/
theorem pab_integral_exp {p s : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hp : (pab a b ha hb).T.IsRegressive (fun _ ↦ p)) (h1 : p.re ≤ c)
    (h2 : ‖factorP a b p‖ ≤ ‖factorP a b (c : ℂ)‖)
    (hs : s ∈ convRegion (pab a b ha hb).T c) (hne : p ≠ s) :
    ConvergesAbs (pab a b ha hb).T (fun t ↦ (pab a b ha hb).T.deltaExp (fun _ ↦ p) t 0) s ∧
    ∫ t in Ici 0, (pab a b ha hb).T.deltaExp (fun _ ↦ p) t 0 *
      laplaceKernel (pab a b ha hb).T s t ∂(pab a b ha hb).T.deltaMeasure = 1 / (s - p) := by
  obtain ⟨hreg, hgap⟩ := mem_convRegion.1 hs
  have hT := forward (isT0_grainSeq (pab a b ha hb))
  have hle := fun t ht ↦ pab_norm_exp_le ha hb hp (isRegressive_ofReal hc) h1 h2 (t := t) ht
  have hE : ConvergesAbs (pab a b ha hb).T
      (fun t ↦ (pab a b ha hb).T.deltaExp (fun _ ↦ p) t 0) s :=
    convergesAbs_of_gap hT hc hreg hgap (BPCh3.isRdContinuous_deltaExp hp hT.zero_mem)
      ⟨1, fun t ht _ ↦ by rw [one_mul]; exact hle t ht⟩
  refine ⟨hE, integral_exp_kernel hT hreg hp hne hE ?_⟩
  obtain ⟨α, hα, h3⟩ := hgap
  have h4 : Tendsto (fun t ↦ Real.exp (-α * t)) (atTopT (pab a b ha hb).T) (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα))).mono_left
      inf_le_left
  refine squeeze_zero_norm' ?_ h4
  filter_upwards [h3, PSW.eventually_mem_atTopT (pab a b ha hb).T,
    eventually_ge_atTopT (pab a b ha hb).T 1] with t h3 ht ht1
  rw [norm_div]
  refine (div_le_div_of_nonneg_right (hle t ht) (norm_nonneg _)).trans ?_
  rw [norm_ratio hT.zero_mem c s ht (by linarith)]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- The Laplace integral of `|e_p|` is at most a constant times `1/|p|`. -/
theorem pab_integral_norm_le {s : ℂ} (hs : 1 + (b : ℂ) * s ≠ 0)
    (hlt : ‖factorP a b ((1 / a : ℝ) : ℂ)‖ < ‖factorP a b s‖) :
    ∃ M, ∀ p : ℝ, p < 0 → 1 + b * p ≠ 0 →
      ConvergesAbs (pab a b ha hb).T
        (fun t ↦ (pab a b ha hb).T.deltaExp (fun _ ↦ (p : ℂ)) t 0) s →
      ∫ t in Ici 0, ‖(pab a b ha hb).T.deltaExp (fun _ ↦ (p : ℂ)) t 0 *
        laplaceKernel (pab a b ha hb).T s t‖ ∂(pab a b ha hb).T.deltaMeasure ≤ M * (1 / -p) := by
  set D := (pab a b ha hb).D
  set ρ := ‖factorP a b ((1 / a : ℝ) : ℂ)‖ / ‖factorP a b s‖
  have hG : 0 < ‖factorP a b s‖ := (norm_nonneg _).trans_lt hlt
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := (div_lt_one hG).2 hlt
  set K := Real.exp (a * |s.re|) + b / (a * ‖factorP a b s‖)
  refine ⟨(1 - ρ)⁻¹ * K, fun p hp hreg hconv ↦ ?_⟩
  have hmono : Monotone fun j ↦ D.t (2 * j) := monotone_nat_of_le_succ fun j ↦
    (D.lt_succ (2 * j)).le.trans (D.lt_succ (2 * j + 1)).le
  have hU : (⋃ j, Ico (D.t (2 * j)) (D.t (2 * j + 2))) = Ici 0 := by
    ext t
    simp only [mem_iUnion, mem_Ico, mem_Ici]
    constructor
    · rintro ⟨j, hj, -⟩
      exact ((pab_t0 ha hb).ge.trans (hmono j.zero_le)).trans hj
    · intro ht
      obtain ⟨n, h1, h2⟩ := D.exists_block ((grainSeq_zero (pab a b ha hb)).trans_le ht)
      obtain ⟨j, rfl | rfl⟩ := n.even_or_odd'
      · exact ⟨j, h1, h2.trans (D.lt_succ (2 * j + 1))⟩
      · exact ⟨j, (D.lt_succ (2 * j)).le.trans h1, h2⟩
  have hd : Pairwise (Function.onFun Disjoint fun j ↦ Ico (D.t (2 * j)) (D.t (2 * j + 2))) :=
    hmono.pairwise_disjoint_on_Ico_succ
  have hconv' := Integrable.norm hconv
  have h1 := hasSum_integral_iUnion (μ := (pab a b ha hb).T.deltaMeasure)
    (fun j ↦ (measurableSet_Ico : MeasurableSet (Ico (D.t (2 * j)) (D.t (2 * j + 2))))) hd
    (by rw [hU]; exact hconv')
  rw [hU] at h1
  have h2 := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_right (K * (1 / -p))
  refine (hasSum_le (fun j ↦ integral_period_le ha hb hp hreg hs j) h1 h2).trans_eq ?_
  ring

variable (x : ℝ)

/-- **Example 5.1**, the series of the paper for the inverse transform. -/
noncomputable def series51 (T : TimeScale) (x t : ℝ) : ℂ :=
  1 + ∑' n, (coeff51 x n : ℂ) * T.deltaExp (fun _ ↦ (pole n : ℂ)) t 0

/-- **Example 5.1**: on `P_{a,b}` the series converges absolutely for every `t > 0`. -/
theorem example_5_1_summable (hreg : ∀ n, 1 + b * pole n ≠ 0) {t : ℝ}
    (ht : t ∈ (pab a b ha hb).T) (ht0 : 0 < t) :
    Summable fun n ↦ ‖(coeff51 x n : ℂ) *
      (pab a b ha hb).T.deltaExp (fun _ ↦ (pole n : ℂ)) t 0‖ := by
  obtain ⟨j, hj1, hj2⟩ := pab_block ha hb ht
  -- a bound `K / |p|` for all `p`
  obtain ⟨K, hK⟩ : ∃ K, ∀ n, ‖(pab a b ha hb).T.deltaExp (fun _ ↦ (pole n : ℂ)) t 0‖ ≤
      K * (1 / -pole n) := by
    have hform : ∀ n, ‖(pab a b ha hb).T.deltaExp (fun _ ↦ (pole n : ℂ)) t 0‖ =
        Real.exp ((t - (pab a b ha hb).D.t (2 * j)) * pole n) *
          ‖factorP a b (pole n : ℂ)‖ ^ j := fun n ↦ by
      rw [pab_exp ha hb (pab_regressive ha hb (by exact_mod_cast hreg n)) j ht hj1 hj2, norm_mul,
        norm_pow, norm_exp_real]
    rcases j with _ | j
    · refine ⟨1 / t, fun n ↦ ?_⟩
      have hp : 0 < -pole n := neg_pos.2 (pole_neg n)
      rw [hform, pow_zero, mul_one, pab_t0, sub_zero, one_div_mul_one_div,
        show t * pole n = -(t * -pole n) by ring]
      exact exp_neg_le (mul_pos ht0 hp)
    · refine ⟨(1 / a + 2 * b / a ^ 2) * ‖factorP a b ((1 / a : ℝ) : ℂ)‖ ^ j, fun n ↦ ?_⟩
      have hp : 0 < -pole n := neg_pos.2 (pole_neg n)
      have h1 := norm_factorP_le ha hb (pole_neg n)
      have h2 : ‖factorP a b (pole n : ℂ)‖ ≤ (1 / a + 2 * b / a ^ 2) * (1 / -pole n) := by
        have h : (1 : ℂ) + (b : ℂ) * (pole n : ℂ) = ((1 + b * pole n : ℝ) : ℂ) := by push_cast; ring
        rw [norm_factorP, Complex.ofReal_re, h, Complex.norm_real, Real.norm_eq_abs]
        have h3 : |1 + b * pole n| ≤ 1 + b * -pole n := by
          have := mul_pos hb hp
          rw [abs_le]; constructor <;> linarith
        have hy : 0 < a * -pole n := mul_pos ha hp
        have h4 : Real.exp (a * pole n) ≤ 1 / (a * -pole n) := by
          rw [show a * pole n = -(a * -pole n) by ring]; exact exp_neg_le hy
        have h5 : Real.exp (a * pole n) ≤ 2 / (a * -pole n) ^ 2 := by
          rw [show a * pole n = -(a * -pole n) by ring, Real.exp_neg, ← one_div,
            div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          have := Real.quadratic_le_exp_of_nonneg hy.le
          nlinarith
        calc _ ≤ Real.exp (a * pole n) * (1 + b * -pole n) := by gcongr
          _ = Real.exp (a * pole n) + Real.exp (a * pole n) * (b * -pole n) := by ring
          _ ≤ 1 / (a * -pole n) + 2 / (a * -pole n) ^ 2 * (b * -pole n) := by gcongr
          _ = _ := by have := (pole_neg n).ne; field_simp; ring
      rw [hform, pow_succ']
      have h6 : Real.exp ((t - (pab a b ha hb).D.t (2 * (j + 1))) * pole n) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hj1) (pole_neg n).le)
      calc _ ≤ 1 * (((1 / a + 2 * b / a ^ 2) * (1 / -pole n)) *
            ‖factorP a b ((1 / a : ℝ) : ℂ)‖ ^ j) := by gcongr
        _ = _ := by ring
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_coeff_div x).mul_left K)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ |coeff51 x n| * (K * (1 / -pole n)) := by gcongr; exact hK n
    _ = _ := by ring

/-- **Example 5.1**, the inverse transform: let `|x| ≤ 1` and let all poles `pₙ` of `F` be
regressive on `P_{a,b}`. Then the Laplace transform of the series `1 + ∑ cₙ(x) e_{pₙ}(t, 0)` is
`F(x, s) = cosh(√s x) / (s cosh √s)`, with absolute convergence, for all `s` in the region of
convergence for `c = 1/a`. -/
theorem example_5_1_series {x : ℝ} (hx : |x| ≤ 1) (hreg : ∀ n, 1 + b * pole n ≠ 0) {s : ℂ}
    (hs : s ∈ convRegion (pab a b ha hb).T (1 / a)) :
    ConvergesAbs (pab a b ha hb).T (series51 (pab a b ha hb).T x) s ∧
      HasLaplace (pab a b ha hb).T (series51 (pab a b ha hb).T x) s (F51 x s) := by
  set T := (pab a b ha hb).T
  have hT : Forward T := forward (isT0_grainSeq (pab a b ha hb))
  have hc : (0 : ℝ) ≤ 1 / a := by positivity
  have hsreg := (mem_convRegion.1 hs).1
  have e1 : ‖factorP a b ((1 / a : ℝ) : ℂ)‖ = Real.exp (a * (1 / a)) * (1 + b * (1 / a)) := by
    have h : (1 : ℂ) + (b : ℂ) * ((1 / a : ℝ) : ℂ) = ((1 + b * (1 / a) : ℝ) : ℂ) := by
      push_cast; ring
    rw [norm_factorP, Complex.ofReal_re, h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hlt : ‖factorP a b ((1 / a : ℝ) : ℂ)‖ < ‖factorP a b s‖ := by
    have h := hs
    rw [example_3_2_region₁ ha hb hc] at h
    rw [e1, norm_factorP]
    simpa only [region2, mem_ofPred_eq, pow_one] using h
  have hs1 : 1 + (b : ℂ) * s ≠ 0 := fun h ↦ by
    rw [norm_factorP s, h, norm_zero, mul_zero] at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  have hpne : ∀ n, (pole n : ℂ) ≠ s := fun n h ↦ by
    rw [← h] at hlt; exact absurd hlt (not_lt.2 (norm_factorP_le ha hb (pole_neg n)))
  have h1le : 1 ≤ ‖factorP a b ((1 / a : ℝ) : ℂ)‖ := by
    rw [e1]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (by have : 0 ≤ b * (1 / a) := by positivity
          linarith)
  have hf0 : ‖factorP a b 0‖ = 1 := by simp [factorP]
  have h0ne : (0 : ℂ) ≠ s := fun h ↦ by rw [← h, hf0] at hlt; linarith
  have hpreg : ∀ n, T.IsRegressive (fun _ ↦ (pole n : ℂ)) := fun n ↦
    pab_regressive ha hb (by exact_mod_cast hreg n)
  have hterm := fun n ↦ pab_integral_exp ha hb hc (hpreg n)
    (by rw [Complex.ofReal_re]; exact (pole_neg n).le.trans hc)
    (norm_factorP_le ha hb (pole_neg n)) hs (hpne n)
  have hone := pab_integral_exp ha hb hc (p := 0) (pab_regressive ha hb (by simp))
    (by simpa using ha.le) (by rw [hf0]; exact h1le) hs h0ne
  obtain ⟨M, hM⟩ := pab_integral_norm_le ha hb hs1 hlt
  set ν := T.deltaMeasure.restrict (Ici 0)
  set F : ℕ → ℝ → ℂ := fun n t ↦
    (coeff51 x n : ℂ) * (T.deltaExp (fun _ ↦ (pole n : ℂ)) t 0 * laplaceKernel T s t)
  have hFi : ∀ n, Integrable (F n) ν := fun n ↦ Integrable.const_mul (hterm n).1 _
  have hFs : Summable fun n ↦ ∫ t, ‖F n t‖ ∂ν := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun t ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_coeff_div x).mul_left M)
    simp only [F, norm_mul (coeff51 x n : ℂ), integral_const_mul, Complex.norm_real,
      Real.norm_eq_abs]
    calc _ ≤ |coeff51 x n| * (M * (1 / -pole n)) := by
          gcongr; exact hM _ (pole_neg n) (hreg n) (hterm n).1
      _ = _ := by ring
  -- the point `0` has measure zero
  have hσ : T.σ 0 = 0 := by
    have h := (pab a b ha hb).D.sigma_dense (pab_star_even ha hb 0) (u := 0) (pab_t0 ha hb).le
      ((pab_t0 ha hb).ge.trans_lt ((pab a b ha hb).D.lt_succ _))
    exact h
  have hnull : ∀ᵐ t ∂ν, t ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
    exact BPCh4.deltaMeasure_singleton_eq_zero hσ
  have hsum : ∀ᵐ t ∂ν, HasSum (fun n ↦ F n t)
      ((series51 T x t - 1) * laplaceKernel T s t) := by
    filter_upwards [hnull, ae_restrict_of_ae T.ae_mem_deltaMeasure,
      ae_restrict_mem measurableSet_Ici] with t h0 ht ht0
    have h := (example_5_1_summable ha hb x hreg ht
      (lt_of_le_of_ne ht0 (Ne.symm h0))).of_norm.hasSum
    rw [series51, add_sub_cancel_left]
    exact (h.mul_right (laplaceKernel T s t)).congr_fun fun n ↦ (mul_assoc _ _ _).symm
  have hint := integrable_of_hasSum hFi hFs hsum
  have hval : ∫ t, (series51 T x t - 1) * laplaceKernel T s t ∂ν = F51 x s - 1 / s := by
    have h1 := hasSum_integral_of_summable_integral_norm hFi hFs
    rw [integral_congr_ae (hsum.mono fun t ht ↦ ht.tsum_eq)] at h1
    refine h1.unique ?_
    have h2 := hasSum_F51 hx h0ne.symm fun n ↦ (hpne n).symm
    convert h2 using 2 with n
    simp only [F, integral_const_mul]
    rw [(hterm n).2, mul_one_div]
  have h1exp : ∀ᵐ t ∂ν, T.deltaExp (fun _ ↦ (0 : ℂ)) t 0 * laplaceKernel T s t =
      laplaceKernel T s t := by
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure] with t ht
    obtain ⟨j, hj1, hj2⟩ := pab_block ha hb ht
    rw [pab_exp ha hb (pab_regressive ha hb (by simp)) j ht hj1 hj2]
    simp [factorP]
  have hk : Integrable (laplaceKernel T s) ν := Integrable.congr hone.1 h1exp
  have hkval : ∫ t, laplaceKernel T s t ∂ν = 1 / s := by
    rw [← integral_congr_ae h1exp, hone.2, sub_zero]
  have hconv : ConvergesAbs T (series51 T x) s :=
    (hint.add hk).congr (ae_of_all _ fun t ↦ by simp only [Pi.add_apply]; ring)
  refine ⟨hconv, hsreg, ?_⟩
  have h := tendsto_deltaIntegral hT hconv
  have hv : ∫ t in Ici 0, series51 T x t * laplaceKernel T s t ∂T.deltaMeasure = F51 x s := by
    have : ∀ t, series51 T x t * laplaceKernel T s t =
      (series51 T x t - 1) * laplaceKernel T s t + laplaceKernel T s t := fun t ↦ by ring
    simp_rw [this]
    rw [integral_add hint hk, hval, hkval, sub_add_cancel]
  rwa [hv] at h

/-- **Example 5.1**, a restriction: if `0` is right-scattered, for example on `hℤ`, the terms of the
series for `x = 0` tend to infinity in absolute value at the point `t = σ(0)`. -/
theorem example_5_1_terms (T : TimeScale) (h0 : (0 : ℝ) ∈ T) (hμ : 0 < T.μ 0)
    (hreg : ∀ n, T.IsRegressive (fun _ ↦ (pole n : ℂ))) :
    Tendsto (fun n ↦ ‖(coeff51 0 n : ℂ) * T.deltaExp (fun _ ↦ (pole n : ℂ)) (T.σ 0) 0‖) atTop
      atTop := by
  have hω : ∀ n : ℕ, (n : ℝ) ≤ omega n ∧ 1 ≤ omega n := fun n ↦ by
    have := Real.pi_gt_three
    have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
    constructor <;> unfold omega <;> nlinarith
  have hlim : Tendsto (fun n : ℕ ↦ 2 * T.μ 0 * (n : ℝ) + -2) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  refine tendsto_atTop_mono (fun n ↦ ?_) hlim
  obtain ⟨h1, h2⟩ := hω n
  have h3 := omega_pos n
  have he : (1 : ℂ) + T.μ 0 • (pole n : ℂ) = ((1 + T.μ 0 * pole n : ℝ) : ℂ) := by
    rw [Complex.real_smul]; push_cast; ring
  rw [T.deltaExp_sigma (hreg n) h0 h0, TimeScale.deltaExp_self, mul_one, he, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, coeff51_eq,
    mul_zero, Real.cos_zero, mul_one, abs_neg, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, mul_one, abs_two, abs_of_pos h3]
  have h4 : T.μ 0 * omega n ^ 2 - 1 ≤ |1 + T.μ 0 * pole n| := by
    have := neg_abs_le (1 + T.μ 0 * pole n)
    rw [pole] at this ⊢; linarith
  calc 2 * T.μ 0 * (n : ℝ) + -2 ≤ 2 * T.μ 0 * omega n - 2 / omega n := by
        have h5 : 2 / omega n ≤ 2 := div_le_self zero_le_two h2
        have h6 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * T.μ 0)
        linarith
    _ = 2 / omega n * (T.μ 0 * omega n ^ 2 - 1) := by field_simp
    _ ≤ _ := by gcongr

/-- **Example 5.1**: so the sum does not converge at `σ(0)` if `0` is right-scattered. -/
theorem example_5_1_diverges (T : TimeScale) (h0 : (0 : ℝ) ∈ T) (hμ : 0 < T.μ 0)
    (hreg : ∀ n, T.IsRegressive (fun _ ↦ (pole n : ℂ))) (L : ℂ) :
    ¬ Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
      (coeff51 0 n : ℂ) * T.deltaExp (fun _ ↦ (pole n : ℂ)) (T.σ 0) 0) atTop (𝓝 L) := by
  intro h
  have h1 := ((h.comp (tendsto_add_atTop_nat 1)).sub h).norm
  simp only [Function.comp_def, Finset.sum_range_succ, add_sub_cancel_left] at h1
  exact not_tendsto_nhds_of_tendsto_atTop (example_5_1_terms T h0 hμ hreg) _ h1

end ErgodicLaplace
