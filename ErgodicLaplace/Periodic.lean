/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicLaplace.Region
import ErgodicPSW.Examples

/-!
# Section 3.1: the periodic representatives `P_{a_k,b_k}` and `h(m_k)ℤ`

## Main statements

* `periodic_region`: for a periodic sequence of extended graininesses the region of convergence of
  (2.1) is the solution set of one inequality (3.2), with the counts in one period as weights.
* `section_3_1_representative`: for every weight vector with natural numbers as entries there is a
  periodic time scale with that region of convergence and that region of exponential stability. It
  has at most one interval in each period, of length `μ* = ∑ c* m*`.

Because of `section_3_blocks` the region of convergence of `T` is therefore the *intersection* of
the regions of its periodic representatives, not the union that is printed for `ROC (E_m[T])` and
`S_C (E_m[T])`.
-/

open Set Filter Topology

namespace ErgodicLaplace

open TimeScale PSW ErgodicPSW
open BPCh3 (IsT0)

variable {ι : Type*} [Fintype ι] {m : ι → ℝ × Bool} {c : ℝ} {T : TimeScale}

/-- The time scale built from a sequence of extended graininesses starts at `0`. -/
theorem isT0_grainSeq (G : GrainSeq) : IsT0 G.T where
  zero_mem := by simpa using G.pt_mem 0
  nonneg _ h := G.nonneg_of_mem h
  not_bddAbove := by
    rintro ⟨B, hB⟩
    obtain ⟨t, ht, h⟩ := G.D.unboundedAbove B
    exact absurd (hB ht) (not_le.2 h)

theorem grainSeq_zero (G : GrainSeq) : G.D.t 0 = 0 := G.pt_zero

/-- If the extended graininesses only take the values `m k`, the points of the solution set of
(3.2) are automatically regressive. -/
theorem isRegressive_of_mem_component (hT : IsT0 T) (D : Decomposition T) (h0 : D.t 0 = 0)
    {l : ℕ → ι} (hl : ∀ n, D.g n = m (l n)) {v : ι → ℝ} (hv : ∀ k, v k ≠ 0) {z : ℂ}
    (hz : z ∈ component m v c) : T.IsRegressive (fun _ ↦ z) := by
  rw [isRegressive_const_iff]
  intro t ht h
  rw [Complex.real_smul] at h
  obtain ⟨n, h1, h2⟩ := D.exists_block (h0.trans_le (hT.nonneg t (T.kappa_subset ht)))
  cases hs : D.star n
  · obtain rfl := D.eq_of_jump hs (T.kappa_subset ht) h1 h2
    rw [D.mu_jump hs] at h
    have h3 := hl n
    have h4 : (m (l n)).2 = false := by rw [← h3]; exact hs
    have h5 : (m (l n)).1 = D.s n := by rw [← h3]; rfl
    rw [← h5] at h
    have h6 : growth m v c < growth m v z := hz
    rw [growth_of_zero h4 h (hv _)] at h6
    exact absurd h6 (not_lt.2 (growth_nonneg _ _ _))
  · rw [(T.mu_eq_zero_iff t).2 (D.sigma_dense hs h1 h2)] at h
    simp at h

/-- **Periodic time scales.** If the extended graininesses are `m (l n)` with `l` periodic, and
`d k` is the number of occurrences of `m k` in one period, the solution set of (2.1) is the
solution set of (3.2) with the weights `d k`. -/
theorem periodic_region [DecidableEq ι] (hT : IsT0 T) (D : Decomposition T) (h0 : D.t 0 = 0)
    {l : ℕ → ι} (hl : ∀ n, D.g n = m (l n)) (hm : ∀ k, 0 < (m k).1) {K : ℕ} (hK : 0 < K)
    (hper : ∀ i, l (i + K) = l i) {d : ι → ℕ} (hd : ∀ k, cnt l K k = d k) (hpos : ∀ k, 0 < d k)
    (hc : 0 ≤ c) : convRegion T c = component m (fun k ↦ (d k : ℝ)) c := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hlim : Tendsto (cfreq l) atTop (𝓝 fun k ↦ (K : ℝ)⁻¹ * d k) := tendsto_pi_nhds.2 fun k ↦ by
    have := tendsto_freq_of_cycleCount (Q := {i | l i = k}) (d := d k) hK
      fun n ↦ by rw [cycleCount_of_periodic hper, hd]
    rwa [div_eq_inv_mul] at this
  have hpos' : ∀ k, (0 : ℝ) < d k := fun k ↦ by exact_mod_cast hpos k
  rw [section_3_tendsto D h0 (labelling_of_eq hl) hm hlim
    (fun k ↦ mul_pos (inv_pos.2 hK') (hpos' k)) hc, component_smul _ _ (inv_pos.2 hK')]
  exact inter_eq_right.2 fun z hz ↦
    isRegressive_of_mem_component hT D h0 hl (fun k ↦ (hpos' k).ne') hz

/-! ### Existence of periodic representatives -/

/-- A periodic sequence of labels with prescribed counts. -/
theorem exists_periodic_labels {J : Type*} [Fintype J] [DecidableEq J] (d : J → ℕ)
    (hd : 0 < ∑ j, d j) : ∃ l : ℕ → J, (∀ i, l (i + ∑ j, d j) = l i) ∧
      ∀ j, cnt l (∑ j, d j) j = d j := by
  set N := ∑ j, d j
  have hcard : Fintype.card (Σ j, Fin (d j)) = N := by simp [N]
  let e : Fin N ≃ Σ j, Fin (d j) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ (e ⟨i % N, Nat.mod_lt _ hd⟩).1, fun i ↦ by simp, fun j ↦ ?_⟩
  have h1 : cnt (fun i ↦ (e ⟨i % N, Nat.mod_lt _ hd⟩).1) N j =
      (Finset.univ.filter fun i : Fin N ↦ (e i).1 = j).card := by
    unfold cnt
    symm
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ ?_) (fun a _ b _ h ↦ Fin.ext h)
      fun i hi ↦ ?_
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_range.2 i.2, ?_⟩
      simp only [Nat.mod_eq_of_lt i.2]; exact hi.2
    · rw [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
      simp only [Nat.mod_eq_of_lt hi.1] at hi
      simpa using hi.2
  rw [h1]
  have h2 : (Finset.univ.filter fun i : Fin N ↦ (e i).1 = j).card =
      (Finset.univ.filter fun x : Σ j, Fin (d j) ↦ x.1 = j).card :=
    Finset.card_equiv e fun i ↦ by simp
  rw [h2]
  have h3 : (Finset.univ.filter fun x : Σ j, Fin (d j) ↦ x.1 = j) =
      Finset.univ.map (Function.Embedding.sigmaMk (β := fun j ↦ Fin (d j)) j) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.sigmaMk_apply]
    constructor
    · rintro rfl; exact ⟨b, rfl⟩
    · rintro ⟨x, hx⟩; exact (congrArg Sigma.fst hx).symm
  rw [h3, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- All intervals merged into one of length `μ* = ∑ c* m*`. -/
noncomputable def merged (m : ι → ℝ × Bool) (v : ι → ℝ) : Option (Scattered m) → ℝ × Bool
  | none => (∑ k with (m k).2 = true, v k * (m k).1, true)
  | some k => ((m k).1, false)

theorem growth_merged (m : ι → ℝ × Bool) (v : ι → ℝ) (z : ℂ) :
    growth (merged m v) (fun k ↦ k.elim 1 fun k ↦ v k) z = growth m v z := by
  unfold growth
  congr 1
  · congr 2
    rw [Finset.sum_filter, Fintype.sum_option]
    simp [merged]
  · rw [Finset.prod_filter, Fintype.prod_option]
    simp only [merged, Bool.true_eq_false, ite_false, one_mul, ite_true, Option.elim]
    exact (Finset.prod_subtype (Finset.univ.filter fun k ↦ (m k).2 = false) (fun k ↦ by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ k)])
      fun k ↦ ‖1 + ((m k).1 : ℂ) * z‖ ^ v k).symm

theorem growth_scattered (hm : ∀ k, (m k).2 = false) (v : ι → ℝ) (z : ℂ) :
    growth m v z = ∏ k, ‖1 + ((m k).1 : ℂ) * z‖ ^ v k := by
  simp [growth, hm]

theorem region_eq_growth (m : ι → ℝ × Bool) (v : ι → ℝ) : region m v = {z | growth m v z < 1} :=
  rfl

/-- **The time scales `P_{a_k,b_k}` and `h(m_k)ℤ`.** For natural numbers `d k > 0` as weights of
the extended graininesses `m k`, not all of them interval lengths, there is a periodic time scale
whose region of convergence is the solution set of (3.2), for every `c`, and whose region of
exponential stability is the region of the companion paper. -/
theorem section_3_1_representative [DecidableEq ι] (hm : ∀ k, 0 < (m k).1) [Nonempty (Scattered m)]
    {d : ι → ℕ} (hd : ∀ k, 0 < d k) : ∃ G : GrainSeq, IsPeriodic G.D.g ∧
      (∀ c, 0 ≤ c → convRegion G.T c = component m (fun k ↦ (d k : ℝ)) c) ∧
      S G.T = region m fun k ↦ (d k : ℝ) := by
  set N := ∑ k : Scattered m, d k
  have hN : 0 < N := Finset.sum_pos (fun k _ ↦ hd k) Finset.univ_nonempty
  obtain ⟨l, hl, hcnt⟩ := exists_periodic_labels (fun k : Scattered m ↦ d k) hN
  have hlen : 0 < pair (fun k ↦ (m k).1) fun k ↦ (d k : ℝ) :=
    Finset.sum_pos (fun k _ ↦ mul_pos (Nat.cast_pos.2 (hd k)) (hm k))
      ⟨(Classical.arbitrary (Scattered m)).1, Finset.mem_univ _⟩
  by_cases hstar : ∃ k, (m k).2 = true
  · -- one interval, followed by the scattered graininesses
    set v : ι → ℝ := fun k ↦ (d k : ℝ)
    have hμ : 0 < ∑ k with (m k).2 = true, v k * (m k).1 :=
      Finset.sum_pos (fun k _ ↦ mul_pos (Nat.cast_pos.2 (hd k)) (hm k))
        (by obtain ⟨k, hk⟩ := hstar; exact ⟨k, by simp [hk]⟩)
    have hmpos : ∀ k, 0 < (merged m v k).1 := by
      rintro (_ | k)
      exacts [hμ, hm k]
    let l' : ℕ → Option (Scattered m) := fun n ↦
      if n % (N + 1) = 0 then none else some (l (n % (N + 1) - 1))
    have hl' : ∀ n, l' (n + (N + 1)) = l' n := fun n ↦ by simp [l']
    let d' : Option (Scattered m) → ℕ := fun k ↦ k.elim 1 fun k ↦ d k
    have hd' : ∀ k, 0 < d' k := by rintro (_ | k); exacts [one_pos, hd k]
    have hcnt' : ∀ k, cnt l' (N + 1) k = d' k := by
      intro k
      have h1 : ∀ i ∈ Finset.range N, l' (i + 1) = some (l i) := fun i hi ↦ by
        have : (i + 1) % (N + 1) = i + 1 := Nat.mod_eq_of_lt (by
          have := Finset.mem_range.1 hi; omega)
        simp [l', this]
      have h0 : l' 0 = none := by simp [l']
      unfold cnt
      rw [Finset.card_filter, Finset.sum_range_succ', h0,
        Finset.sum_congr rfl fun i hi ↦ by rw [h1 i hi]]
      rcases k with _ | k
      · simp [d']
      · have := hcnt k
        unfold cnt at this
        rw [Finset.card_filter] at this
        simpa [d'] using this
    obtain ⟨k₀, hk₀⟩ := Finite.exists_min fun k ↦ (merged m v k).1
    let G : GrainSeq :=
      { s := fun n ↦ (merged m v (l' n)).1
        star := fun n ↦ (merged m v (l' n)).2
        pos := fun n ↦ hmpos _
        tendsto := tendsto_sum_of_le (hmpos k₀) fun n ↦ hk₀ _
        maximal := fun n hn ↦ by
          have h1 : n % (N + 1) = 0 := by
            by_contra h
            simp [l', h, merged] at hn
          have h2 : (n + 1) % (N + 1) = 1 := by
            rw [Nat.add_mod, h1, Nat.mod_eq_of_lt (show 1 < N + 1 by omega), zero_add,
              Nat.mod_eq_of_lt (show 1 < N + 1 by omega)]
          simp [l', h2, merged] }
    have hG : ∀ n, G.D.g n = merged m v (l' n) := fun n ↦ by rw [G.D_g]
    have hv' : (fun k ↦ (d' k : ℝ)) = fun k ↦ k.elim 1 fun k ↦ v k := by
      funext k; rcases k with _ | k <;> simp [d', v]
    refine ⟨G, ⟨N + 1, N.succ_pos, fun n ↦ by rw [hG, hG, hl']⟩, fun c hc ↦ ?_, ?_⟩
    · rw [periodic_region (isT0_grainSeq G) G.D (grainSeq_zero G) hG hmpos N.succ_pos hl' hcnt'
        hd' hc, hv']
      ext z
      simp only [component, mem_ofPred_eq, growth_merged]
    · rw [cyclic_region G.D (labelling_of_eq hG) N.succ_pos
        (fun k n ↦ by rw [cycleCount_of_periodic hl', hcnt']) hd'
        (Finset.sum_pos (fun k _ ↦ mul_pos (Nat.cast_pos.2 (hd' k)) (hmpos k))
          Finset.univ_nonempty), hv', region_eq_growth, region_eq_growth]
      simp only [growth_merged, v]
  · -- purely discrete
    have hdisc : ∀ k, (m k).2 = false := fun k ↦ by
      by_contra h; exact hstar ⟨k, by simpa using h⟩
    have : Nonempty ι := ⟨(Classical.arbitrary (Scattered m)).1⟩
    obtain ⟨k₀, hk₀⟩ := Finite.exists_min fun k ↦ (m k).1
    let G : GrainSeq :=
      { s := fun n ↦ (m (l n)).1
        star := fun _ ↦ false
        pos := fun n ↦ hm _
        tendsto := tendsto_sum_of_le (hm k₀) fun n ↦ hk₀ _
        maximal := by simp }
    have hG : ∀ n, G.D.g n = m (l n : ι) := fun n ↦ by
      rw [G.D_g]; exact Prod.ext rfl (hdisc _).symm
    have hcnt' : ∀ k, cnt (fun n ↦ (l n : ι)) N k = d k := fun k ↦ by
      rw [← hcnt ⟨k, hdisc k⟩]
      unfold cnt
      simp only [Subtype.ext_iff]
      rfl
    have hl' : ∀ i, (l (i + N) : ι) = l i := fun i ↦ by rw [hl]
    exact ⟨G, ⟨N, hN, fun n ↦ by rw [hG, hG, hl]⟩,
      fun c hc ↦ periodic_region (isT0_grainSeq G) G.D (grainSeq_zero G) hG hm hN hl' hcnt' hd hc,
      cyclic_region G.D (labelling_of_eq hG) hN
        (fun k n ↦ by rw [cycleCount_of_periodic hl', hcnt']) hd hlen⟩

end ErgodicLaplace
