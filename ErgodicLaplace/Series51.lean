/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Example51
import ErgodicLaplace.PartialFraction
import ErgodicLaplace.Inversion

/-!
# Example 5.1: estimates on `P_{a,b}` for the series of the inverse transform

On `P_{a,b}` we compute `e_z(t, 0) = exp(u z) (exp(a z) (1 + b z))ʲ` for `t = j (a + b) + u`,
`0 ≤ u ≤ a`, and estimate the Laplace integral of `|e_p|` for real `p < 0`. The bound is a constant
times `1/|p|`, with a constant that does not depend on `p` (`integral_period_le`, one period).
-/

open Set Filter Topology MeasureTheory

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW
open BPCh3 (IsT0 HasLaplace laplaceKernel)

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

/-! ### The exponential function on `P_{a,b}` -/

theorem pab_star_even (j : ℕ) : (pab a b ha hb).D.star (2 * j) = true := by
  change decide (2 * j % 2 = 0) = true; simp

theorem pab_star_odd (j : ℕ) : (pab a b ha hb).D.star (2 * j + 1) = false := by
  change decide ((2 * j + 1) % 2 = 0) = false; simp

theorem pab_s_even (j : ℕ) :
    (pab a b ha hb).D.t (2 * j + 1) = (pab a b ha hb).D.t (2 * j) + a := by
  change (pab a b ha hb).pt (2 * j + 1) = (pab a b ha hb).pt (2 * j) + a
  rw [GrainSeq.pt_succ]; congr 1; simp [pab]

theorem pab_s_odd (j : ℕ) :
    (pab a b ha hb).D.t (2 * j + 2) = (pab a b ha hb).D.t (2 * j + 1) + b := by
  change (pab a b ha hb).pt (2 * j + 1 + 1) = (pab a b ha hb).pt (2 * j + 1) + b
  rw [GrainSeq.pt_succ]; congr 1
  have : (2 * j + 1) % 2 = 1 := by omega
  simp [pab, this]

theorem pab_zero_mem : (0 : ℝ) ∈ (pab a b ha hb).T := (isT0_grainSeq _).zero_mem

/-- The factor of one period. -/
noncomputable def factorP (a b : ℝ) (z : ℂ) : ℂ := Complex.exp (a * z) * (1 + b * z)

theorem pab_exp_dense {z : ℂ} (j : ℕ) {t : ℝ} (ht : t ∈ (pab a b ha hb).T)
    (h1 : (pab a b ha hb).D.t (2 * j) ≤ t) (h2 : t ≤ (pab a b ha hb).D.t (2 * j + 1)) :
    (pab a b ha hb).T.deltaExp (fun _ ↦ z) t 0 =
      Complex.exp (((t - (pab a b ha hb).D.t (2 * j) : ℝ) : ℂ) * z) *
        (pab a b ha hb).T.deltaExp (fun _ ↦ z) ((pab a b ha hb).D.t (2 * j)) 0 :=
  deltaExp_dense _ (pab_zero_mem ha hb) z (pab_star_even ha hb j) ht h1 h2

theorem pab_mu_odd (j : ℕ) : (pab a b ha hb).T.μ ((pab a b ha hb).D.t (2 * j + 1)) = b := by
  rw [(pab a b ha hb).D.mu_jump (pab_star_odd ha hb j), Decomposition.s, pab_s_odd]; ring

theorem pab_exp_even {z : ℂ} (hz : (pab a b ha hb).T.IsRegressive (fun _ ↦ z)) (j : ℕ) :
    (pab a b ha hb).T.deltaExp (fun _ ↦ z) ((pab a b ha hb).D.t (2 * j)) 0 =
      factorP a b z ^ j := by
  induction j with
  | zero =>
    have : (pab a b ha hb).D.t (2 * 0) = 0 := grainSeq_zero _
    rw [this, TimeScale.deltaExp_self, pow_zero]
  | succ j ih =>
    have h1 := (pab a b ha hb).D.jump _ (pab_star_odd ha hb j)
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, ← h1, TimeScale.deltaExp_sigma _ hz
      ((pab a b ha hb).D.mem _) (pab_zero_mem ha hb), pab_mu_odd, pab_exp_dense ha hb j
      ((pab a b ha hb).D.mem _) ((pab a b ha hb).D.lt_succ _).le le_rfl, ih, pab_s_even,
      add_sub_cancel_left, factorP, Complex.real_smul, pow_succ]
    ring

theorem pab_exp {z : ℂ} (hz : (pab a b ha hb).T.IsRegressive (fun _ ↦ z)) (j : ℕ) {t : ℝ}
    (ht : t ∈ (pab a b ha hb).T) (h1 : (pab a b ha hb).D.t (2 * j) ≤ t)
    (h2 : t ≤ (pab a b ha hb).D.t (2 * j + 1)) :
    (pab a b ha hb).T.deltaExp (fun _ ↦ z) t 0 =
      Complex.exp (((t - (pab a b ha hb).D.t (2 * j) : ℝ) : ℂ) * z) * factorP a b z ^ j := by
  rw [pab_exp_dense ha hb j ht h1 h2, pab_exp_even ha hb hz]

theorem pab_regressive {z : ℂ} (h : 1 + (b : ℂ) * z ≠ 0) :
    (pab a b ha hb).T.IsRegressive (fun _ ↦ z) := by
  rw [isRegressive_const_iff]
  intro t ht h1
  set D := (pab a b ha hb).D
  have h0 : D.t 0 = 0 := grainSeq_zero _
  obtain ⟨n, hn1, hn2⟩ := D.exists_block (h0.trans_le ((isT0_grainSeq _).nonneg t ht.1))
  obtain ⟨j, rfl | rfl⟩ := n.even_or_odd'
  · have := ((pab a b ha hb).T.mu_eq_zero_iff t).2
      (D.sigma_dense (pab_star_even ha hb j) hn1 hn2)
    rw [this] at h1; simp at h1
  · rw [D.eq_of_jump (pab_star_odd ha hb j) ht.1 hn1 hn2, pab_mu_odd, Complex.real_smul] at h1
    exact h h1

theorem factorP_ne_zero {z : ℂ} (h : 1 + (b : ℂ) * z ≠ 0) : factorP a b z ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) h

theorem norm_factorP (z : ℂ) : ‖factorP a b z‖ = Real.exp (a * z.re) * ‖1 + (b : ℂ) * z‖ := by
  rw [factorP, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]

/-! ### Estimates for negative real `p` -/

theorem exp_neg_le {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 1 / y := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hy (by linarith [Real.add_one_le_exp y])

theorem norm_exp_real (u p : ℝ) : ‖Complex.exp ((u : ℂ) * (p : ℂ))‖ = Real.exp (u * p) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.ofReal_re]

include ha hb in
/-- The factors of the terms of the series are not larger than that of `c = 1/a`. -/
theorem norm_factorP_le {p : ℝ} (hp : p < 0) :
    ‖factorP a b p‖ ≤ ‖factorP a b ((1 / a : ℝ) : ℂ)‖ := by
  have e : ∀ q : ℝ, ‖factorP a b (q : ℂ)‖ = Real.exp (a * q) * |1 + b * q| := fun q ↦ by
    have h : (1 : ℂ) + (b : ℂ) * (q : ℂ) = ((1 + b * q : ℝ) : ℂ) := by push_cast; ring
    rw [norm_factorP, Complex.ofReal_re, h, Complex.norm_real, Real.norm_eq_abs]
  rw [e, e, mul_one_div_cancel ha.ne']
  have h1 : |1 + b * p| ≤ 1 + b * -p := by
    have := mul_pos hb (neg_pos.2 hp)
    rw [abs_le]; constructor <;> linarith
  have hE : Real.exp (a * p) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ha.le hp.le)
  have h2 := exp_neg_le (mul_pos ha (neg_pos.2 hp))
  have h3 : Real.exp (a * p) * (b * -p) ≤ b / a := by
    rw [show a * p = -(a * -p) by ring]
    calc _ ≤ 1 / (a * -p) * (b * -p) := by
          have := mul_pos hb (neg_pos.2 hp); gcongr
      _ = b / a := by have : p ≠ 0 := hp.ne; field_simp
  have h4 : |1 + b * (1 / a)| = 1 + b / a := by
    rw [abs_of_pos (by positivity), mul_one_div]
  have h5 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  calc _ ≤ Real.exp (a * p) * (1 + b * -p) := by gcongr
    _ ≤ 1 + b / a := by rw [mul_add, mul_one]; linarith
    _ ≤ Real.exp 1 * |1 + b * (1 / a)| := by
        rw [h4]; exact le_mul_of_one_le_left (by positivity) h5

/-- The `Δ`-integral of `exp (p (t - t₂ⱼ))` over an interval of `P_{a,b}`. -/
theorem integral_dense_exp {p : ℝ} (hp : p < 0) (hreg : 1 + b * p ≠ 0) (j : ℕ) :
    ∫ t in Ico ((pab a b ha hb).D.t (2 * j)) ((pab a b ha hb).D.t (2 * j + 1)),
      Real.exp ((t - (pab a b ha hb).D.t (2 * j)) * p) ∂(pab a b ha hb).T.deltaMeasure ≤
        1 / -p := by
  set D := (pab a b ha hb).D
  have hT0 := pab_zero_mem ha hb
  have hregc : (pab a b ha hb).T.IsRegressive (fun _ ↦ (p : ℂ)) :=
    pab_regressive ha hb (by exact_mod_cast hreg)
  have hpc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne
  have hrd := BPCh3.isRdContinuous_deltaExp hregc hT0
  have h1 := (pab a b ha hb).T.deltaIntegral_eq_sub_of_hasDeltaDerivAt
    ((isRdContinuous_const _ (p : ℂ)).mul hrd)
    (fun t ht ↦ (pab a b ha hb).T.hasDeltaDerivAt_deltaExp hregc hT0 ht.1)
    (D.mem (2 * j)) (D.mem (2 * j + 1))
  have hN : factorP a b (p : ℂ) ^ j ≠ 0 :=
    pow_ne_zero _ (factorP_ne_zero (by exact_mod_cast hreg))
  have h2 : ∫ t in Ico (D.t (2 * j)) (D.t (2 * j + 1)),
      ((Real.exp ((t - D.t (2 * j)) * p) : ℝ) : ℂ) ∂(pab a b ha hb).T.deltaMeasure =
        (Real.exp (a * p) - 1) / p := by
    rw [TimeScale.deltaIntegral_of_le _ _ (D.lt_succ _).le] at h1
    have h3 : ∫ t in Ico (D.t (2 * j)) (D.t (2 * j + 1)),
        (p : ℂ) * (pab a b ha hb).T.deltaExp (fun _ ↦ (p : ℂ)) t 0
          ∂(pab a b ha hb).T.deltaMeasure =
        ((p : ℂ) * factorP a b (p : ℂ) ^ j) * ∫ t in Ico (D.t (2 * j)) (D.t (2 * j + 1)),
          ((Real.exp ((t - D.t (2 * j)) * p) : ℝ) : ℂ) ∂(pab a b ha hb).T.deltaMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (pab a b ha hb).T.ae_mem_deltaMeasure,
        ae_restrict_mem measurableSet_Ico] with t ht ht2
      rw [pab_exp ha hb hregc j ht ht2.1 ht2.2.le]
      push_cast; ring
    have h4 := h3.symm.trans h1
    have v1 : (pab a b ha hb).T.deltaExp (fun _ ↦ (p : ℂ)) (D.t (2 * j + 1)) 0 =
        Complex.exp ((a : ℂ) * p) * factorP a b (p : ℂ) ^ j := by
      rw [pab_exp ha hb hregc j (D.mem _) (D.lt_succ _).le le_rfl, pab_s_even,
        add_sub_cancel_left]
    rw [v1, pab_exp_even ha hb hregc] at h4
    rw [eq_div_iff hpc]
    refine mul_right_cancel₀ hN ?_
    push_cast at h4 ⊢
    linear_combination h4
  rw [integral_complex_ofReal] at h2
  have h5 : ∫ t in Ico (D.t (2 * j)) (D.t (2 * j + 1)),
      Real.exp ((t - D.t (2 * j)) * p) ∂(pab a b ha hb).T.deltaMeasure =
        (Real.exp (a * p) - 1) / p := by exact_mod_cast h2
  rw [h5, div_neg, ← neg_div, div_le_div_right_of_neg hp]
  linarith [Real.exp_pos (a * p)]

/-- The bound for one period of the Laplace integral of `e_p`. -/
theorem integral_period_le {p : ℝ} (hp : p < 0) (hreg : 1 + b * p ≠ 0) {s : ℂ}
    (hs : 1 + (b : ℂ) * s ≠ 0) (j : ℕ) :
    ∫ t in Ico ((pab a b ha hb).D.t (2 * j)) ((pab a b ha hb).D.t (2 * j + 2)),
      ‖(pab a b ha hb).T.deltaExp (fun _ ↦ (p : ℂ)) t 0 * laplaceKernel (pab a b ha hb).T s t‖
        ∂(pab a b ha hb).T.deltaMeasure ≤
      (‖factorP a b ((1 / a : ℝ) : ℂ)‖ / ‖factorP a b s‖) ^ j *
        ((Real.exp (a * |s.re|) + b / (a * ‖factorP a b s‖)) * (1 / -p)) := by
  set T := (pab a b ha hb).T
  set D : Decomposition T := (pab a b ha hb).D
  have hT0 := pab_zero_mem ha hb
  have hregp : T.IsRegressive (fun _ ↦ (p : ℂ)) :=
    pab_regressive ha hb (by exact_mod_cast hreg)
  have hregs : T.IsRegressive (fun _ ↦ s) := pab_regressive ha hb hs
  have hrd := (BPCh3.isRdContinuous_deltaExp hregp hT0).mul
    (BPCh3.isRdContinuous_laplaceKernel hT0 hregs)
  have hG : 0 < ‖factorP a b s‖ := norm_pos_iff.2 (factorP_ne_zero hs)
  have hP := norm_factorP_le ha hb hp
  set G := ‖factorP a b s‖
  set P := ‖factorP a b ((1 / a : ℝ) : ℂ)‖
  have hP0 : 0 ≤ P := norm_nonneg _
  have hle1 := (D.lt_succ (2 * j)).le
  have hle2 := (D.lt_succ (2 * j + 1)).le
  have hp' : 0 < -p := neg_pos.2 hp
  rw [← Ico_union_Ico_eq_Ico hle1 hle2, setIntegral_union
    (Set.disjoint_left.2 fun t (h1 : t ∈ Ico _ _) (h2 : t ∈ Ico _ _) ↦ absurd h1.2 (not_lt.2 h2.1))
    measurableSet_Ico (hrd.integrableOn_Ico (D.mem _) (D.mem _)).norm
    (hrd.integrableOn_Ico (D.mem _) (D.mem _)).norm]
  have hpow : ∀ x : ℝ, 0 ≤ x → ‖factorP a b (p : ℂ)‖ ^ j * x / G ^ j ≤ (P / G) ^ j * x :=
    fun x hx ↦ by
    rw [div_pow, div_mul_eq_mul_div]
    gcongr
  -- the interval
  have hdense : ∫ t in Ico (D.t (2 * j)) (D.t (2 * j + 1)),
      ‖T.deltaExp (fun _ ↦ (p : ℂ)) t 0 * laplaceKernel T s t‖ ∂T.deltaMeasure ≤
        (P / G) ^ j * (Real.exp (a * |s.re|) * (1 / -p)) := by
    have hexpint : IntegrableOn (fun t ↦ Real.exp ((t - D.t (2 * j)) * p))
        (Ico (D.t (2 * j)) (D.t (2 * j + 1))) T.deltaMeasure :=
      (IsRdContinuous.of_continuousOn (by fun_prop : Continuous fun t ↦
        Real.exp ((t - D.t (2 * j)) * p)).continuousOn).integrableOn_Ico (D.mem _) (D.mem _)
    calc _ ≤ ∫ t in Ico (D.t (2 * j)) (D.t (2 * j + 1)),
          ((P / G) ^ j * Real.exp (a * |s.re|)) * Real.exp ((t - D.t (2 * j)) * p)
            ∂T.deltaMeasure := by
          refine integral_mono_ae (hrd.integrableOn_Ico (D.mem _) (D.mem _)).norm
            (hexpint.const_mul _) ?_
          filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure,
            ae_restrict_mem measurableSet_Ico] with t ht ht2
          have hσ : T.σ t = t := D.sigma_dense (pab_star_even ha hb j) ht2.1 ht2.2
          have hu : 0 ≤ t - D.t (2 * j) := sub_nonneg.2 ht2.1
          have hu2 : t - D.t (2 * j) ≤ a := by
            have := pab_s_even ha hb j; linarith [ht2.2]
          rw [norm_mul, laplaceKernel_eq hT0 hregs ht, hσ, pab_exp ha hb hregp j ht ht2.1 ht2.2.le,
            pab_exp ha hb hregs j ht ht2.1 ht2.2.le, norm_mul, norm_inv, norm_mul, norm_pow,
            norm_pow, norm_exp_real, Complex.norm_exp, Complex.re_ofReal_mul, mul_inv,
            ← Real.exp_neg]
          have e1 : Real.exp (-((t - D.t (2 * j)) * s.re)) ≤ Real.exp (a * |s.re|) := by
            refine Real.exp_le_exp.2 ?_
            have h1 := neg_abs_le s.re
            have h2 := abs_nonneg s.re
            nlinarith [mul_le_mul_of_nonneg_right hu2 h2, mul_le_mul_of_nonneg_left h1 hu]
          have e2 := hpow (Real.exp (a * |s.re|) * Real.exp ((t - D.t (2 * j)) * p)) (by positivity)
          calc _ = ‖factorP a b (p : ℂ)‖ ^ j * (Real.exp (-((t - D.t (2 * j)) * s.re)) *
                Real.exp ((t - D.t (2 * j)) * p)) / G ^ j := by ring
            _ ≤ ‖factorP a b (p : ℂ)‖ ^ j * (Real.exp (a * |s.re|) *
                Real.exp ((t - D.t (2 * j)) * p)) / G ^ j := by gcongr
            _ ≤ _ := by rw [mul_assoc]; exact e2
      _ = ((P / G) ^ j * Real.exp (a * |s.re|)) * ∫ t in Ico (D.t (2 * j)) (D.t (2 * j + 1)),
            Real.exp ((t - D.t (2 * j)) * p) ∂T.deltaMeasure := integral_const_mul _ _
      _ ≤ ((P / G) ^ j * Real.exp (a * |s.re|)) * (1 / -p) :=
          mul_le_mul_of_nonneg_left (integral_dense_exp ha hb hp hreg j) (by positivity)
      _ = _ := by ring
  -- the jump
  have hjump : ∫ t in Ico (D.t (2 * j + 1)) (D.t (2 * j + 1 + 1)),
      ‖T.deltaExp (fun _ ↦ (p : ℂ)) t 0 * laplaceKernel T s t‖ ∂T.deltaMeasure ≤
        (P / G) ^ j * (b / (a * G) * (1 / -p)) := by
    have h1 := D.jump _ (pab_star_odd ha hb j)
    have h2 := T.deltaIntegral_sigma
      (f := fun t ↦ ‖T.deltaExp (fun _ ↦ (p : ℂ)) t 0 * laplaceKernel T s t‖) (D.mem (2 * j + 1))
    rw [h1, TimeScale.deltaIntegral_of_le _ _ hle2, pab_mu_odd, smul_eq_mul] at h2
    rw [h2, norm_mul, laplaceKernel_eq hT0 hregs (D.mem _), h1,
      show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pab_exp_even ha hb hregs,
      pab_exp ha hb hregp j (D.mem _) hle1 le_rfl, pab_s_even, add_sub_cancel_left, norm_mul,
      norm_inv, norm_pow, norm_pow, norm_exp_real]
    have h3 : Real.exp (a * p) ≤ 1 / (a * -p) := by
      rw [show a * p = -(a * -p) by ring]; exact exp_neg_le (mul_pos ha hp')
    have e2 := hpow (b / (a * G) * (1 / -p)) (by positivity)
    calc _ = ‖factorP a b (p : ℂ)‖ ^ j * (b * Real.exp (a * p) / G) / G ^ j := by
          rw [pow_succ, mul_inv]; ring
      _ ≤ ‖factorP a b (p : ℂ)‖ ^ j * (b * (1 / (a * -p)) / G) / G ^ j := by gcongr
      _ = ‖factorP a b (p : ℂ)‖ ^ j * (b / (a * G) * (1 / -p)) / G ^ j := by
          congr 2; field_simp
      _ ≤ _ := e2
  calc _ ≤ _ := add_le_add hdense hjump
    _ = _ := by ring

end ErgodicLaplace
