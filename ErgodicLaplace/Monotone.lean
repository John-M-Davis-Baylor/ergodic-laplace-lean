/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Region

/-!
# Comparison of the regions (3.2) with half planes and Hilger disks

For real `c` and `0 < m ≤ m'`, `|1 + m z| ≥ 1 + m c` implies `|1 + m' z| ≥ 1 + m' c`: the Hilger
real part grows with the graininess. So every region (3.2) contains the exterior
`{Re_{μ_min} z > c}` of the disk for the smallest graininess, which contains `{Re z > c}`. These
are the conservative estimates mentioned at the end of Section 3.
-/

open Set Filter Topology

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW

theorem hilger_mono {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) {z : ℂ}
    (h : 1 + a * c ≤ ‖1 + (a : ℂ) * z‖) : 1 + b * c ≤ ‖1 + (b : ℂ) * z‖ := by
  have hb : 0 < b := ha.trans_le hab
  set t := a / b
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hb).2 hab
  have hta : t * b = a := div_mul_cancel₀ _ hb.ne'
  have h1 : (1 : ℂ) + (a : ℂ) * z = ((1 - t : ℝ) : ℂ) + (t : ℂ) * (1 + (b : ℂ) * z) := by
    rw [← hta]; push_cast; ring
  have h2 : ‖(1 : ℂ) + (a : ℂ) * z‖ ≤ (1 - t) + t * ‖1 + (b : ℂ) * z‖ := by
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg ht0.le]
  have h3 : t * (1 + b * c) ≤ t * ‖1 + (b : ℂ) * z‖ := by
    have : t * (1 + b * c) = t + a * c := by rw [← hta]; ring
    linarith
  exact le_of_mul_le_mul_left h3 ht0

theorem hilger_mono_lt {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) {z : ℂ}
    (h : 1 + a * c < ‖1 + (a : ℂ) * z‖) : 1 + b * c < ‖1 + (b : ℂ) * z‖ := by
  -- apply the weak form with a slightly larger `c`
  set c' := (‖1 + (a : ℂ) * z‖ - 1) / a
  have h1 : a * c' = ‖1 + (a : ℂ) * z‖ - 1 := by simp only [c']; field_simp
  have h2 : c < c' := by
    refine lt_of_mul_lt_mul_left ?_ ha.le
    rw [h1]; linarith
  have h3 := hilger_mono (c := c') ha hab (z := z) (by rw [h1]; linarith)
  have := mul_lt_mul_of_pos_left h2 (ha.trans_le hab)
  linarith

/-- The half plane `Re z > c` is contained in the exterior of every Hilger disk. -/
theorem hilger_of_re {b c : ℝ} (hb : 0 < b) {z : ℂ} (h : c < z.re) :
    1 + b * c < ‖1 + (b : ℂ) * z‖ := by
  have h1 : (1 + (b : ℂ) * z).re = 1 + b * z.re := by simp
  have h2 := Complex.re_le_norm (1 + (b : ℂ) * z)
  rw [h1] at h2
  have := mul_lt_mul_of_pos_left h hb
  linarith

variable {ι : Type*} [Fintype ι] {m : ι → ℝ × Bool} {v : ι → ℝ} {c : ℝ}

theorem asympRegressive_of_mem (hv : ∀ k, 0 < v k) {z : ℂ} (hz : z ∈ component m v c) :
    AsympRegressive m z := fun k hk h ↦ by
  have h1 : growth m v c < growth m v z := hz
  rw [growth_of_zero hk h (hv k).ne'] at h1
  exact absurd h1 (not_lt.2 (growth_nonneg _ _ _))

theorem gapWeight_nonpos_iff {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) {z : ℂ}
    (hz : 1 + (a : ℂ) * z ≠ 0) : gapWeight c z (a, false) ≤ 0 ↔ 1 + a * c ≤ ‖1 + (a : ℂ) * z‖ := by
  have h1 : ‖(1 : ℂ) + (a : ℂ) * c‖ = 1 + a * c := by
    have : (1 : ℂ) + (a : ℂ) * c = ((1 + a * c : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [gapWeight, weight_false, weight_false, h1, sub_nonpos,
    Real.log_le_log_iff (by positivity) (norm_pos_iff.2 hz)]

theorem gapWeight_neg_iff {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) {z : ℂ}
    (hz : 1 + (a : ℂ) * z ≠ 0) : gapWeight c z (a, false) < 0 ↔ 1 + a * c < ‖1 + (a : ℂ) * z‖ := by
  have h1 : ‖(1 : ℂ) + (a : ℂ) * c‖ = 1 + a * c := by
    have : (1 : ℂ) + (a : ℂ) * c = ((1 + a * c : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [gapWeight, weight_false, weight_false, h1, sub_neg,
    Real.log_lt_log_iff (by positivity) (norm_pos_iff.2 hz)]

theorem component_of_neg [Nonempty ι] (hm : ∀ k, 0 < (m k).1) (hv : ∀ k, 0 < v k) (hc : 0 ≤ c)
    {z : ℂ} (hz : AsympRegressive m z) (h : ∀ k, gapWeight c z (m k) < 0) :
    z ∈ component m v c := by
  rw [mem_component_iff (asympRegressive_ofReal hc hm) hz]
  exact Finset.sum_neg (fun k _ ↦ mul_neg_of_pos_of_neg (hv k) (h k)) Finset.univ_nonempty

/-- **The conservative estimate `Re z > c`** is contained in every region (3.2), so in the region of
convergence. -/
theorem halfPlane_subset_component [Nonempty ι] (hm : ∀ k, 0 < (m k).1) (hv : ∀ k, 0 < v k)
    (hc : 0 ≤ c) : {z : ℂ | c < z.re} ⊆ component m v c := by
  intro z hz
  have hne : ∀ a : ℝ, 0 < a → 1 + (a : ℂ) * z ≠ 0 := fun a ha h ↦ by
    have := hilger_of_re ha hz
    rw [h, norm_zero] at this
    linarith [mul_nonneg ha.le hc]
  refine component_of_neg hm hv hc (fun k _ ↦ hne _ (hm k)) fun k ↦ ?_
  rcases hk : m k with ⟨a, b⟩
  have ha : 0 < a := by have := hm k; rwa [hk] at this
  cases b
  · exact (gapWeight_neg_iff ha hc (hne a ha)).2 (hilger_of_re ha hz)
  · have := mul_lt_mul_of_pos_left (show c < z.re from hz) ha
    simp only [gapWeight, weight_true, Complex.ofReal_re]; linarith

/-- **The conservative estimate `Re_{μ_min} z > c`** for purely discrete `M_∞` is contained in every
region (3.2). -/
theorem hilger_subset_component [Nonempty ι] (hm : ∀ k, 0 < (m k).1) (hs : ∀ k, (m k).2 = false)
    (hv : ∀ k, 0 < v k) (hc : 0 ≤ c) {a : ℝ} (ha : 0 < a) (hmin : ∀ k, a ≤ (m k).1) :
    {z : ℂ | 1 + a * c < ‖1 + (a : ℂ) * z‖} ⊆ component m v c := by
  intro z hz
  have h1 : ∀ k, 1 + (m k).1 * c < ‖1 + ((m k).1 : ℂ) * z‖ := fun k ↦
    hilger_mono_lt ha (hmin k) hz
  have hne : ∀ k, 1 + ((m k).1 : ℂ) * z ≠ 0 := fun k h ↦ by
    have := h1 k
    rw [h, norm_zero] at this
    linarith [mul_nonneg (hm k).le hc]
  refine component_of_neg hm hv hc (fun k _ ↦ hne k) fun k ↦ ?_
  rw [show m k = ((m k).1, false) from Prod.ext rfl (hs k)]
  exact (gapWeight_neg_iff (hm k) hc (hne k)).2 (h1 k)

end ErgodicLaplace
