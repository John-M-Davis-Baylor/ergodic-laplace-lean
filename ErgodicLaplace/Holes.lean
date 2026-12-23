/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Components

/-!
# Connected components of closed sublevel sets of the Morse function

`profile m A d x y` is `exp (A x) ∏ ((1 + mᵢ x)² + (mᵢ y)²) ^ dᵢ`, a constant multiple of `1 / f²`
for the function `f` of (3.3). The region of convergence is a superlevel set of `profile`, and its
complement is a closed sublevel set.

## Main statements

* `profile_shift`: moving the line `Re z = c` to the imaginary axis replaces `m` by `m / (1 + m c)`.
* `card_holes`: the complement of the region has one more component than there are saddles outside
  the closure of the complement.
* `isPreconnected_superlevel`: the region itself is always connected. So what "disconnects" in the
  paper is the boundary and the complement of the region of convergence.
-/

open Set Filter Topology

namespace ErgodicLaplace

open ErgodicPSW

/-! ### Counting components by a finite set of separating vertical lines -/

theorem card_components_of_map {X : Type*} [TopologicalSpace X] {n : ℕ} {f : X → Fin n}
    (hc : Continuous f) (hs : Function.Surjective f) (hp : ∀ k, IsPreconnected (f ⁻¹' {k})) :
    Nat.card (ConnectedComponents X) = n := by
  have hbij : Function.Bijective hc.connectedComponentsLift := by
    constructor
    · intro a b h
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
      change f x = f y at h
      rw [ConnectedComponents.coe_eq_coe']
      exact (hp (f y)).subset_connectedComponent (x := y) rfl h
    · intro k
      obtain ⟨x, rfl⟩ := hs k
      exact ⟨x, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

theorem isPreconnected_vertical {X : Set ℂ} {x a b : ℝ}
    (h : ∀ t ∈ uIcc a b, (⟨x, t⟩ : ℂ) ∈ X) :
    ∃ t ⊆ X, (⟨x, a⟩ : ℂ) ∈ t ∧ (⟨x, b⟩ : ℂ) ∈ t ∧ IsPreconnected t := by
  have hcont : Continuous fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  refine ⟨(fun t : ℝ ↦ (⟨x, t⟩ : ℂ)) '' uIcc a b, by rintro _ ⟨t, ht, rfl⟩; exact h t ht,
    ⟨a, left_mem_uIcc, rfl⟩, ⟨b, right_mem_uIcc, rfl⟩, ?_⟩
  exact isPreconnected_uIcc.image _
    (hcont.comp (by fun_prop : Continuous fun t : ℝ ↦ (x, t))).continuousOn

theorem isPreconnected_horizontal {X : Set ℂ} {y a b : ℝ}
    (h : ∀ t ∈ uIcc a b, (⟨t, y⟩ : ℂ) ∈ X) :
    ∃ t ⊆ X, (⟨a, y⟩ : ℂ) ∈ t ∧ (⟨b, y⟩ : ℂ) ∈ t ∧ IsPreconnected t := by
  have hcont : Continuous fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  refine ⟨(fun t : ℝ ↦ (⟨t, y⟩ : ℂ)) '' uIcc a b, by rintro _ ⟨t, ht, rfl⟩; exact h t ht,
    ⟨a, left_mem_uIcc, rfl⟩, ⟨b, right_mem_uIcc, rfl⟩, ?_⟩
  exact isPreconnected_uIcc.image _
    (hcont.comp (by fun_prop : Continuous fun t : ℝ ↦ (t, y))).continuousOn

/-- Three connected pieces in a row. -/
theorem chain_three {X : Set ℂ} {a b c d : ℂ}
    (h1 : ∃ t ⊆ X, a ∈ t ∧ b ∈ t ∧ IsPreconnected t)
    (h2 : ∃ t ⊆ X, b ∈ t ∧ c ∈ t ∧ IsPreconnected t)
    (h3 : ∃ t ⊆ X, c ∈ t ∧ d ∈ t ∧ IsPreconnected t) :
    ∃ t ⊆ X, a ∈ t ∧ d ∈ t ∧ IsPreconnected t := by
  obtain ⟨t1, s1, a1, b1, p1⟩ := h1
  obtain ⟨t2, s2, a2, b2, p2⟩ := h2
  obtain ⟨t3, s3, a3, b3, p3⟩ := h3
  exact ⟨t1 ∪ t2 ∪ t3, union_subset (union_subset s1 s2) s3, Or.inl (Or.inl a1), Or.inr b3,
    (p1.union _ b1 a2 p2).union _ (Or.inr b2) a3 p3⟩

/-- If a set contains with `x + i y` all `x + i y'`, `|y'| ≤ |y|`, and the finite set `Z` of real
numbers separates its real trace, the set has `|Z| + 1` components. -/
theorem card_components_vertical {X : Set ℂ} {Z : Set ℝ} (hZ : Z.Finite)
    (hv : ∀ x y y' : ℝ, |y'| ≤ |y| → (⟨x, y⟩ : ℂ) ∈ X → (⟨x, y'⟩ : ℂ) ∈ X)
    (hne : ∀ z ∈ X, z.re ∉ Z)
    (hseg : ∀ x y : ℝ, (⟨x, 0⟩ : ℂ) ∈ X → (⟨y, 0⟩ : ℂ) ∈ X → (∀ s ∈ Z, ¬(x < s ∧ s < y)) →
      ∀ u ∈ Icc x y, (⟨u, 0⟩ : ℂ) ∈ X)
    (h0 : ∃ p : ℝ, (⟨p, 0⟩ : ℂ) ∈ X ∧ ∀ s ∈ Z, p < s)
    (h1 : ∀ z ∈ Z, ∃ p > z, (⟨p, 0⟩ : ℂ) ∈ X ∧ ∀ s ∈ Z, ¬(z < s ∧ s < p)) :
    Nat.card (ConnectedComponents X) = Z.ncard + 1 := by
  have hfin : ∀ x, (Z ∩ Iio x).Finite := fun x ↦ hZ.subset inter_subset_left
  have hlt : ∀ x, (Z ∩ Iio x).ncard < Z.ncard + 1 := fun x ↦
    Nat.lt_succ_of_le (Set.ncard_le_ncard inter_subset_left hZ)
  let f : X → Fin (Z.ncard + 1) := fun z ↦ ⟨(Z ∩ Iio (z : ℂ).re).ncard, hlt _⟩
  -- equal counts mean that no separating line is in between
  have hcount : ∀ x y : ℝ, x ≤ y → x ∉ Z → (Z ∩ Iio x).ncard = (Z ∩ Iio y).ncard →
      ∀ s ∈ Z, ¬(x < s ∧ s < y) := by
    rintro x y hxy hx he s hs ⟨h2, h3⟩
    have : (Z ∩ Iio x).ncard < (Z ∩ Iio y).ncard :=
      Set.ncard_lt_ncard ⟨fun u hu ↦ ⟨hu.1, lt_of_lt_of_le hu.2 hxy⟩, fun hsub ↦
        absurd (hsub ⟨hs, h3⟩).2 (not_lt.2 h2.le)⟩ (hfin y)
    omega
  refine card_components_of_map (f := f) ?_ ?_ ?_
  · refine (IsLocallyConstant.iff_eventually_eq _).2 (fun z ↦ ?_) |>.continuous
    have h2 : ∀ᶠ x in 𝓝 (z : ℂ).re, ∀ s ∈ Z, (s < x ↔ s < (z : ℂ).re) := by
      rw [hZ.eventually_all]
      intro s hs
      rcases lt_trichotomy s (z : ℂ).re with h | h | h
      · filter_upwards [lt_mem_nhds h] with x hx; exact iff_of_true hx h
      · exact absurd (h ▸ hs) (hne _ z.2)
      · filter_upwards [gt_mem_nhds h] with x hx
        exact iff_of_false (not_lt.2 hx.le) (not_lt.2 h.le)
    have h3 : Tendsto (fun w : X ↦ (w : ℂ).re) (𝓝 z) (𝓝 (z : ℂ).re) :=
      (Complex.continuous_re.comp continuous_subtype_val).tendsto z
    filter_upwards [h3.eventually h2] with w hw
    refine Fin.ext ?_
    change (Z ∩ Iio (w : ℂ).re).ncard = (Z ∩ Iio (z : ℂ).re).ncard
    congr 1
    ext s
    exact and_congr_right fun hs ↦ hw s hs
  · have key : ∀ k ≤ Z.ncard, ∃ p : ℝ, (⟨p, 0⟩ : ℂ) ∈ X ∧ (Z ∩ Iio p).ncard = k := by
      intro k
      induction k with
      | zero =>
        intro _
        obtain ⟨p, hp, h2⟩ := h0
        refine ⟨p, hp, ?_⟩
        rw [show Z ∩ Iio p = ∅ from eq_empty_of_forall_notMem fun s hs ↦
          absurd hs.2 (not_lt.2 (h2 s hs.1).le), Set.ncard_empty]
      | succ k ih =>
        intro hk
        obtain ⟨p, hp, h2⟩ := ih (by omega)
        have h3 : (Z ∩ Ici p).Nonempty := by
          by_contra hcon
          have : Z ∩ Iio p = Z := inter_eq_left.2 fun s hs ↦ by
            by_contra h; exact hcon ⟨s, hs, (not_lt.1 h : p ≤ s)⟩
          rw [this] at h2; omega
        obtain ⟨z, ⟨hz, hpz⟩, hmin⟩ := (hZ.subset inter_subset_left).exists_minimalFor id _ h3
        obtain ⟨q, hq, hqX, h4⟩ := h1 z hz
        refine ⟨q, hqX, ?_⟩
        have h5 : Z ∩ Iio q = insert z (Z ∩ Iio p) := by
          ext s
          rw [mem_insert_iff]
          constructor
          · rintro ⟨hs, hsq⟩
            rcases lt_or_ge s p with h6 | h6
            · exact Or.inr ⟨hs, h6⟩
            · refine Or.inl ?_
              rcases lt_trichotomy s z with h7 | h7 | h7
              · exact absurd (hmin (j := s) ⟨hs, h6⟩ h7.le) (not_le.2 h7)
              · exact h7
              · exact absurd ⟨h7, hsq⟩ (h4 s hs)
          · rintro (rfl | ⟨hs, h6⟩)
            · exact ⟨hz, hq⟩
            · exact ⟨hs, lt_of_lt_of_le h6 ((show p ≤ z from hpz).trans (le_of_lt hq))⟩
        rw [h5, Set.ncard_insert_of_notMem
            (fun h : z ∈ Z ∩ Iio p ↦ absurd h.2 (not_lt.2 (show p ≤ z from hpz))) (hfin p), h2]
    intro k
    obtain ⟨p, hp, h2⟩ := key k (Nat.lt_succ_iff.1 k.2)
    exact ⟨⟨_, hp⟩, Fin.ext h2⟩
  · intro k
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    refine isPreconnected_of_forall_pair ?_
    rintro _ ⟨⟨z, hz⟩, hzk, rfl⟩ _ ⟨⟨w, hw⟩, hwk, rfl⟩
    wlog hzw : z.re ≤ w.re generalizing z w
    · obtain ⟨t, h2, h3, h4, h5⟩ := this w hw hwk z hz hzk (le_of_not_ge hzw)
      exact ⟨t, h2, h4, h3, h5⟩
    have hkz : (Z ∩ Iio z.re).ncard = k := congrArg Fin.val hzk
    have hkw : (Z ∩ Iio w.re).ncard = k := congrArg Fin.val hwk
    have hmem : ∀ x y : ℝ, (⟨x, y⟩ : ℂ) ∈ X → (Z ∩ Iio x).ncard = k →
        (⟨x, y⟩ : ℂ) ∈ Subtype.val '' (f ⁻¹' {k}) := fun x y h h' ↦ ⟨⟨_, h⟩, Fin.ext h', rfl⟩
    have hvert : ∀ u : ℂ, u ∈ X → ∀ t ∈ uIcc u.im 0, (⟨u.re, t⟩ : ℂ) ∈ X := fun u hu t ht ↦ by
      refine hv _ u.im _ ?_ hu
      rcases mem_uIcc.1 ht with h | h
      · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]
      · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]; exact h.2
    have hno := hcount _ _ hzw (hne z hz) (hkz.trans hkw.symm)
    have hz0 := hvert z hz 0 right_mem_uIcc
    have hw0 := hvert w hw 0 right_mem_uIcc
    refine chain_three (b := ⟨z.re, 0⟩) (c := ⟨w.re, 0⟩)
      (isPreconnected_vertical (x := z.re) (a := z.im) fun t ht ↦ hmem _ _ (hvert z hz t ht) hkz)
      (isPreconnected_horizontal fun t ht ↦ ?_)
      (isPreconnected_vertical (x := w.re) (b := w.im) fun t ht ↦
        hmem _ _ (hvert w hw t (by rwa [uIcc_comm])) hkw)
    rw [uIcc_of_le hzw] at ht
    refine hmem _ _ (hseg _ _ hz0 hw0 hno t ht) (le_antisymm ?_ ?_)
    · rw [← hkw]
      exact Set.ncard_le_ncard (fun s hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩) (hfin _)
    · rw [← hkz]
      exact Set.ncard_le_ncard (fun s hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 ht.1⟩) (hfin _)

theorem card_components_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) := by
  refine Nat.card_congr ⟨e.continuous.connectedComponentsMap,
    e.symm.continuous.connectedComponentsMap, fun a ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    exact congrArg ConnectedComponents.mk (e.symm_apply_apply x)
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    exact congrArg ConnectedComponents.mk (e.apply_symm_apply x)

/-! ### The closed sublevel set at level one -/

variable {J : Type*} [Fintype J] {m : J → ℝ} {A : ℝ} {d : J → ℝ}

/-- A gap on the real axis between two points of the closed set contains a saddle above level
one. -/
theorem exists_saddle_gt (hd : ∀ i, 0 < d i) {a b y : ℝ} (ha : profile m A d a 0 ≤ 1)
    (hb : profile m A d b 0 ≤ 1) (hay : a ≤ y) (hyb : y ≤ b) (hy : 1 < profile m A d y 0) :
    ∃ z, RegAt m z 0 ∧ slope m A d z = 0 ∧ 1 < profile m A d z 0 ∧ a < z ∧ z < b := by
  have hc : Continuous fun x ↦ profile m A d x 0 :=
    (continuous_profile (m := m) (A := A) hd).comp (g := fun p : ℝ × ℝ ↦ profile m A d p.1 p.2)
      (f := fun x : ℝ ↦ (x, (0 : ℝ))) (by fun_prop)
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y, hay, hyb⟩ hc.continuousOn
  have h1 : 1 < profile m A d z 0 := hy.trans_le (hmax ⟨hay, hyb⟩)
  have haz : a < z := lt_of_le_of_ne hz.1 (by rintro rfl; linarith)
  have hzb : z < b := lt_of_le_of_ne hz.2 (by rintro rfl; linarith)
  have hreg : RegAt m z 0 := regAt_of_profile_ne_zero hd (by linarith)
  have h2 := (hmax.isLocalMax (Icc_mem_nhds haz hzb)).hasDerivAt_eq_zero
    (hasDerivAt_profile_x hreg)
  rw [logDx_real, mul_eq_zero_iff_left (profile_pos hreg).ne'] at h2
  exact ⟨z, hreg, h2, h1, haz, hzb⟩

theorem card_closed_one (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hA0 : 0 ≤ A) [Nonempty J] :
    Nat.card (ConnectedComponents {z : ℂ | profile m A d z.re z.im ≤ 1}) =
      {x | RegAt m x 0 ∧ slope m A d x = 0 ∧ 1 < profile m A d x 0}.ncard + 1 := by
  set Z := {x | RegAt m x 0 ∧ slope m A d x = 0 ∧ 1 < profile m A d x 0}
  have hZ : Z.Finite := (highSaddles_finite_card hm hd hA0 (Or.inr ‹_›)).1.subset
    fun x hx ↦ ⟨hx.1, hx.2.1, hx.2.2.le⟩
  have hpole : ∀ i, (⟨-1 / m i, 0⟩ : ℂ) ∈ {z : ℂ | profile m A d z.re z.im ≤ 1} := fun i ↦ by
    simp only [mem_ofPred_eq]; rw [profile_pole hd hm]; exact zero_le_one
  refine card_components_vertical hZ (fun x y y' h hz ↦ (profile_mono hd x h).trans hz)
    (fun z hz hzZ ↦ ?_) (fun x y hx hy hno u hu ↦ ?_) ?_ fun z hz ↦ ?_
  · exact absurd ((profile_mono hd z.re (by simp)).trans hz) (not_le.2 hzZ.2.2)
  · by_contra hcon
    obtain ⟨z, h1, h2, h3, h4⟩ := exists_saddle_gt hd hx hy hu.1 hu.2 (not_le.1 hcon)
    exact hno z ⟨h1, h2, h3⟩ h4
  · rcases Z.eq_empty_or_nonempty with h | h
    · obtain ⟨i⟩ := ‹Nonempty J›
      exact ⟨-1 / m i, hpole i, by simp [h]⟩
    · obtain ⟨z, hz, hmin⟩ := hZ.exists_minimalFor id _ h
      obtain ⟨x, h1, h2⟩ := exists_left hm hd hA0 hz.1 hz.2.1
      refine ⟨x, h2.le, fun s hs ↦ lt_of_lt_of_le h1 ?_⟩
      rcases le_total z s with h3 | h3
      exacts [h3, hmin hs h3]
  · rcases (Z ∩ Ioi z).eq_empty_or_nonempty with h | h
    · obtain ⟨x, h1, h2⟩ := exists_right hm hd hA0 hz.1 hz.2.1
      exact ⟨x, h1, h2.le, fun s hs h3 ↦ (eq_empty_iff_forall_notMem.1 h) s ⟨hs, h3.1⟩⟩
    · obtain ⟨w, hw, hmin⟩ := (hZ.subset inter_subset_left).exists_minimalFor id _ h
      obtain ⟨i, h1, h2⟩ := exists_pole_between hm hd (Or.inr ‹_›) hw.2 hz.2.1 hw.1.2.1 hz.1
        hw.1.1
      refine ⟨-1 / m i, h1, hpole i, fun s hs h3 ↦ ?_⟩
      have h4 := hmin (j := s) ⟨hs, h3.1⟩ (h3.2.le.trans h2.le)
      exact absurd (h3.2.trans h2) (not_lt.2 h4)

/-! ### Moving the line `Re z = c` to the imaginary axis -/

/-- The graininess seen from `c`. -/
noncomputable def shifted (m : J → ℝ) (c : ℝ) (i : J) : ℝ := m i / (1 + m i * c)

omit [Fintype J] in
theorem shifted_pos (hm : ∀ i, 0 < m i) {c : ℝ} (hc : 0 ≤ c) (i : J) : 0 < shifted m c i :=
  div_pos (hm i) (by have := mul_nonneg (hm i).le hc; linarith)

omit [Fintype J] in
theorem factor_shift {c : ℝ} {i : J} (h : 1 + m i * c ≠ 0) (x : ℝ) :
    1 + m i * (x + c) = (1 + m i * c) * (1 + shifted m c i * x) := by
  unfold shifted; field_simp; ring

/-- The function `profile`, seen from `c`. -/
theorem profile_shift (hm : ∀ i, 0 < m i) {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    profile m A d (x + c) y = profile m A d c 0 * profile (shifted m c) A d x y := by
  have h1 : ∀ i, 0 < 1 + m i * c := fun i ↦ by have := mul_nonneg (hm i).le hc; linarith
  unfold profile
  rw [mul_mul_mul_comm, ← Real.exp_add, ← Finset.prod_mul_distrib]
  congr 1
  · congr 1; ring
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.mul_rpow (by positivity) (by positivity), factor_shift (h1 i).ne']
    have h2 : m i = (1 + m i * c) * shifted m c i := by
      unfold shifted; field_simp [(h1 i).ne']
    have h3 : m i * y = (1 + m i * c) * (shifted m c i * y) := by rw [← mul_assoc, ← h2]
    rw [h3]
    congr 1
    ring

theorem slope_shift (hm : ∀ i, 0 < m i) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    slope m A d (x + c) = slope (shifted m c) A d x := by
  have h1 : ∀ i, 0 < 1 + m i * c := fun i ↦ by have := mul_nonneg (hm i).le hc; linarith
  unfold ErgodicPSW.slope
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [factor_shift (h1 i).ne', ← div_div]
  congr 1
  rw [shifted, div_mul_eq_mul_div]

theorem profile_level_pos (hm : ∀ i, 0 < m i) {c : ℝ} (hc : 0 ≤ c) : 0 < profile m A d c 0 :=
  profile_pos (regAt_real.2 fun i ↦ by have := mul_nonneg (hm i).le hc; linarith)

/-- The saddles of `f` outside the closed set `{profile ≤ profile at c}`. -/
def saddlesAbove (m : J → ℝ) (A : ℝ) (d : J → ℝ) (c : ℝ) : Set ℝ :=
  {x | RegAt m x 0 ∧ slope m A d x = 0 ∧ profile m A d c 0 < profile m A d x 0}

/-- **The components of the complement of the region of convergence.** The set
`{profile ≤ profile at c}` has one more component than there are saddles above its level. -/
theorem card_holes (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hA0 : 0 ≤ A) [Nonempty J] {c : ℝ}
    (hc : 0 ≤ c) :
    Nat.card (ConnectedComponents {z : ℂ | profile m A d z.re z.im ≤ profile m A d c 0}) =
      (saddlesAbove m A d c).ncard + 1 := by
  have hK := profile_level_pos (A := A) (d := d) hm hc
  let e : ℂ ≃ₜ ℂ := Homeomorph.addRight (-(c : ℂ))
  have he : ∀ z : ℂ, z ∈ {z : ℂ | profile m A d z.re z.im ≤ profile m A d c 0} ↔
      e z ∈ {z : ℂ | profile (shifted m c) A d z.re z.im ≤ 1} := fun z ↦ by
    have h1 : profile m A d z.re z.im =
        profile m A d c 0 * profile (shifted m c) A d (e z).re (e z).im := by
      rw [show z.re = (e z).re + c by simp [e], show z.im = (e z).im by simp [e]]
      exact profile_shift hm hc _ _
    simp only [mem_ofPred_eq]
    rw [h1, mul_le_iff_le_one_right hK]
  rw [card_components_congr (e.subtype he), card_closed_one (shifted_pos hm hc) hd hA0]
  congr 1
  rw [← Set.ncard_image_of_injective _ (add_left_injective c)]
  congr 1
  ext x
  have h3 : ∀ x, RegAt (shifted m c) x 0 ↔ RegAt m (x + c) 0 := fun x ↦ by
    rw [regAt_real, regAt_real]
    refine forall_congr' fun i ↦ ?_
    have : (1 + m i * c) ≠ 0 := by have := mul_nonneg (hm i).le hc; linarith
    rw [factor_shift this, mul_ne_zero_iff_left this]
  constructor
  · rintro ⟨u, ⟨a1, a2, a3⟩, rfl⟩
    refine ⟨(h3 u).1 a1, (slope_shift hm hc u).trans a2, ?_⟩
    simp only
    rw [profile_shift hm hc, lt_mul_iff_one_lt_right hK]; exact a3
  · rintro ⟨a1, a2, a3⟩
    refine ⟨x - c, ⟨(h3 _).2 (by simpa using a1), ?_, ?_⟩, by simp⟩
    · rw [← slope_shift hm hc]; simpa using a2
    · rw [← lt_mul_iff_one_lt_right hK, ← profile_shift hm hc]; simpa using a3

/-! ### The region itself is connected -/

/-- Along the real axis to the right of `c`, `profile` is larger than at `c`. -/
theorem profile_lt_of_lt (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hA0 : 0 ≤ A) [Nonempty J]
    {c x : ℝ} (hc : 0 ≤ c) (hx : c < x) : profile m A d c 0 < profile m A d x 0 := by
  unfold profile
  refine mul_lt_mul' (Real.exp_le_exp.2 (by gcongr)) ?_
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _) (Real.exp_pos _)
  refine Finset.prod_lt_prod_of_nonempty₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_) Finset.univ_nonempty
  · have := mul_nonneg (hm i).le hc; positivity
  · have h1 := mul_nonneg (hm i).le hc
    have h2 := mul_lt_mul_of_pos_left hx (hm i)
    refine Real.rpow_lt_rpow (by positivity) ?_ (hd i)
    nlinarith

/-- High up, `profile` is large, uniformly on bounded intervals. -/
theorem exists_height (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hA0 : 0 ≤ A) [Nonempty J]
    (a K : ℝ) : ∃ H > 0, ∀ x ≥ a, ∀ y : ℝ, H ≤ |y| → K < profile m A d x y := by
  set C := Real.exp (A * a) * ∏ i, (m i ^ 2) ^ d i
  have hC : 0 < C := mul_pos (Real.exp_pos _)
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (by have := hm i; positivity) _)
  have hD : 0 < ∑ i, d i := Finset.sum_pos (fun i _ ↦ hd i) Finset.univ_nonempty
  have h1 : Tendsto (fun y : ℝ ↦ C * (y ^ 2) ^ (∑ i, d i)) atTop atTop :=
    ((tendsto_rpow_atTop hD).comp (tendsto_pow_atTop two_ne_zero)).const_mul_atTop hC
  obtain ⟨H, hH⟩ := eventually_atTop.1 (h1.eventually_gt_atTop K)
  refine ⟨max H 1, by positivity, fun x hx y hy ↦ ?_⟩
  have hy0 : 0 < |y| := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hy)
  refine (hH |y| ((le_max_left _ _).trans hy)).trans_le ?_
  rw [Real.rpow_sum_of_pos (by positivity), mul_assoc, ← Finset.prod_mul_distrib]
  unfold profile
  refine mul_le_mul (Real.exp_le_exp.2 (by gcongr)) (Finset.prod_le_prod₀ (fun i _ ↦ ?_)
    fun i _ ↦ ?_) (Finset.prod_nonneg fun i _ ↦ ?_) (Real.exp_pos _).le
  · positivity
  · rw [← Real.mul_rpow (by positivity) (by positivity), sq_abs, mul_pow]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (1 + m i * x)]) (hd i).le
  · positivity

/-- **The solution set of (3.2) is always connected.** -/
theorem isPreconnected_superlevel (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hA0 : 0 ≤ A)
    [Nonempty J] {c : ℝ} (hc : 0 ≤ c) :
    IsPreconnected {z : ℂ | profile m A d c 0 < profile m A d z.re z.im} := by
  set X := {z : ℂ | profile m A d c 0 < profile m A d z.re z.im}
  have hbase : ∀ t : ℝ, (⟨c + 1, t⟩ : ℂ) ∈ X := fun t ↦
    (profile_lt_of_lt hm hd hA0 hc (lt_add_one c)).trans_le (profile_mono hd _ (by simp))
  refine isPreconnected_of_forall (⟨c + 1, 0⟩ : ℂ) fun z hz ↦ ?_
  obtain ⟨H, hH0, hH⟩ := exists_height hm hd hA0 (min (c + 1) z.re) (profile m A d c 0)
  -- the height at which we travel, on the side of `z`
  obtain ⟨h, hh1, hh2⟩ : ∃ h : ℝ, H ≤ |h| ∧ ∀ t ∈ uIcc h z.im, |z.im| ≤ |t| := by
    rcases le_total 0 z.im with h0 | h0
    · refine ⟨H + z.im, by rw [abs_of_nonneg (by linarith)]; linarith, fun t ht ↦ ?_⟩
      rw [uIcc_of_ge (by linarith)] at ht
      rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans ht.1)]; exact ht.1
    · refine ⟨-H + z.im, by rw [abs_of_nonpos (by linarith)]; linarith, fun t ht ↦ ?_⟩
      rw [uIcc_of_le (by linarith)] at ht
      rw [abs_of_nonpos h0, abs_of_nonpos (ht.2.trans h0)]; linarith [ht.2]
  exact chain_three (b := ⟨c + 1, h⟩) (c := ⟨z.re, h⟩) (isPreconnected_vertical fun t _ ↦ hbase t)
    (isPreconnected_horizontal fun t ht ↦ hH t ht.1 h hh1)
    (isPreconnected_vertical (b := z.im) fun t ht ↦ (show _ < _ from hz).trans_le
      (profile_mono hd _ (hh2 t ht)))

end ErgodicLaplace
