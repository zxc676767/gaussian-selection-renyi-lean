import Curve10RefRank
import RepeatMinimum

/-! For a fixed order window independent of the alphabet size, the
minimum and every tie can be found on the reduced two-level list. -/
noncomputable section
open Set Real
namespace Selection
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem gaussian_curve10_ref_min_candidate (ha : 1 < α) (hr : α-1 ≤ 1/70)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (TwoPattern p ⌈exp h⌉₊ 0 ∨ TwoPattern p (⌈exp h⌉₊-1) 1) ∨
    ∃ l : ℕ, 1 < l ∧ 1+l ≤ n ∧ TwoPattern p 1 l :=
  reg8_pattern ha hp he (gaussian_curve10_ref_two ha hr hp he hm)
    (gaussian_short9_min_shape ha hp he (Or.inl (by linarith only [hr])) hm)

theorem gaussian_curve10_ref_min_reduced_iff (ha : 1 < α) (hr : α-1 ≤ 1/70)
    (hh : h ∈ Icc 0 (log n)) :
    IsMinOn gaussianWidth (reg8List n α h) p ↔
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := by
  constructor
  · intro hm
    obtain ⟨r,_,hu,he,_,_,hb⟩ := gaussianWidth_extrema ha hh
    have hu' : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
      isMinOn_iff.mpr fun q hq => (hb q hq.1 hq.2).1
    obtain ⟨q,hq,σ,eq⟩ := reg8_list_orbit ha hu he (gaussian_curve10_ref_two ha hr hu he hu')
      (gaussian_short9_min_shape ha hu he (Or.inl (by linarith only [hr])) hu')
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine isMinOn_iff.mpr fun s hs => ?_
    exact (isMinOn_iff.mp hm q hq).trans (hw.symm.trans_le (isMinOn_iff.mp hu' s hs))
  intro hm
  exact isMinOn_iff.mpr fun q hq => isMinOn_iff.mp hm q ⟨hq.1.1,hq.1.2.1⟩

theorem gaussian_curve10_ref_min_reduced_orbit_iff (ha : 1 < α) (hr : α-1 ≤ 1/70)
    (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ q ∈ reg8List n α h, IsMinOn gaussianWidth (reg8List n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨q,hq,σ,eq⟩ := reg8_list_orbit ha hp he (gaussian_curve10_ref_two ha hr hp he hm)
      (gaussian_short9_min_shape ha hp he (Or.inl (by linarith only [hr])) hm)
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine ⟨q,hq,(gaussian_curve10_ref_min_reduced_iff ha hr hh).mpr ?_,σ,eq⟩
    exact isMinOn_iff.mpr fun r h => hw.symm.trans_le (isMinOn_iff.mp hm r h)
  rintro ⟨q,hq,hm,σ,rfl⟩
  have hq' := (gaussian_curve10_ref_min_reduced_iff ha hr hh).mp hm
  exact ⟨law_permute hq.1.1 σ,(entropy_permute α q σ).trans hq.1.2.1,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm q σ).trans_le (isMinOn_iff.mp hq' r h)⟩

theorem gaussian_curve10_ref_face_exception (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (h3 : 2 < (positiveMasses p).card) :
    1/70 < α-1 ∧ α < 24/17 ∧ (positiveSupport p).card ≤ 1 + rankN (√111) ∧
      h < 59 := by
  obtain ⟨v,hs⟩ := curve10_face_solution ha hp he hm
  have hlo : 1/70 < α-1 := lt_of_not_ge fun hb =>
    not_lt_of_ge (hs.curve10_ref_two ha hb hm) h3
  have hns := box8_exception h3
  have hhi : α < 24/17 := lt_of_not_ge fun hb => hns (hs.local_small_end hb hm)
  have hn := hs.curve10_ref_rank ha hm h3
  refine ⟨hlo,hhi,hn,?_⟩
  linarith only [curve10_ref_rank_entropy ha hp he (by norm_num) (by norm_num) hn]

theorem gaussian_curve10_ref_face_low (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : α-1 ≤ 1/37)
    (hs : 1 + rankN (√77.7) < (positiveSupport p).card ∨ 42.35 ≤ h)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    (positiveMasses p).card ≤ 2 := by
  obtain ⟨v,hv⟩ := curve10_face_solution ha hp he hm
  by_contra! h3
  have hn := hv.curve10_ref_rank_low ha hr hm h3
  rcases hs with h|h
  · exact h.not_le hn
  linarith only [h,curve10_ref_rank_entropy ha hp he (by norm_num) (by norm_num) hn]

theorem gaussian_curve10_ref_face_two (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : α-1 ≤ 1/70 ∨ 24/17 ≤ α ∨ 1 + rankN (√111) < (positiveSupport p).card ∨ 59 ≤ h)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    (positiveMasses p).card ≤ 2 := by
  by_contra! h3
  obtain ⟨h1,h2,hc,hh⟩ := gaussian_curve10_ref_face_exception ha hp he hm h3
  rcases hr with h|h|h|h
  · exact h1.not_le h
  · exact h2.not_le h
  · exact h.not_le hc
  exact hh.not_le h

/-- An absolute, order-independent entropy threshold for the
two-mass conclusion, in natural logarithms. -/
theorem gaussian_curve10_ref_entropy_two (ha : 1 < α) (hh : 59 ≤ h)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 := by
  apply gaussian_curve10_ref_face_two ha hp he (Or.inr (Or.inr (Or.inr hh)))
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

theorem gaussian_curve10_ref_face_candidate (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : α-1 ≤ 1/70)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    ∃ q ∈ reg8List n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨v,hs⟩ := curve10_face_solution ha hp he hm
  exact reg8_list_orbit ha hp he (hs.curve10_ref_two ha hr hm)
    (hs.short9_min_shape ha (Or.inl (by linarith only [hr])) hm)

variable {v : Fin n → ℝ}

theorem curve10_ref_box_bound (hc : Box8Case α h p v)
    (hu : 2 < (positiveMasses p).card) :
    n ≤ 1 + rankN (gap9Radius (α-1)) ∧ n ≤ 1 + rankN (√111) ∧ 1/70 < α-1 ∧ h < 59 ∧
      (α-1 ≤ 1/37 → n ≤ 1 + rankN (√77.7) ∧ h < 42.35) := by
  obtain ⟨hb,_,_,_,_,hf,hs,_,_,_,hm⟩ := hc
  have hp : 0 < α-1 := by linarith only [hb]
  have hloc : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  have ha : 1 < α := sub_pos.mp hp
  have hn := hs.gap9_min_exception ha hloc (box8_exception hu)
  rw [support_all_iff.mp hf] at hn
  have hb1 : 1/70 < α-1 := by
    by_contra! hlow
    exact not_lt_of_ge (gaussian_curve10_ref_two ha hlow hs.law hs.level hm) hu
  have hh : h < 59 := by
    by_contra! hlarge
    exact not_lt_of_ge (gaussian_curve10_ref_entropy_two ha hlarge hs.law hs.level hm) hu
  have hn' := hs.curve10_ref_rank ha hloc hu
  rw [support_all_iff.mp hf] at hn'
  refine ⟨hn,hn',hb1,hh,fun h37 => ?_⟩
  have hn37 := hs.curve10_ref_rank_low ha h37 hloc hu
  have hlt := curve10_ref_rank_entropy ha hs.law hs.level (by norm_num) (by norm_num) hn37
  rw [support_all_iff.mp hf] at hn37
  exact ⟨hn37,by linarith only [hlt]⟩

/-- Necessity and sufficiency for the global two-level assertion,
with an absolute bound on the dimensions in the second statement. -/
theorem gaussian_curve10_ref_box_iff :
    (∀ {m : ℕ} [NeZero m] {q : Fin m → ℝ} {a b : ℝ}, 1 < a → Law q → entropy a q = b →
      IsMinOn gaussianWidth {x | Law x ∧ entropy a x = b} q →
      (positiveMasses q).card ≤ 2) ↔
    (∀ {m : ℕ} [NeZero m] {q w : Fin m → ℝ} {a b : ℝ},
      m ≤ 1 + rankN (√111) → 1/70 < a-1 → b < 59 →
      (a-1 ≤ 1/37 → m ≤ 1 + rankN (√77.7) ∧ b < 42.35) →
      Box8Case a b q w → (positiveMasses q).card ≤ 2) := by
  constructor
  · intro h m _ q w a b _ _ _ _ hc
    obtain ⟨hb,_,_,_,_,_,hs,_,_,_,hm⟩ := hc
    exact h (by linarith only [hb] : 1 < a) hs.law hs.level hm
  intro h m _ q a b ha hq he hm
  rcases gaussian_box8_finite ha hq he hm with ht|⟨l,hl,r,w,_,hc,hu⟩
  · exact ht
  letI : NeZero l := hl
  obtain ⟨_,hn,hb,he,h37⟩ := curve10_ref_box_bound hc hu
  exact False.elim (not_lt_of_ge (h hn hb he h37 hc) hu)

end Selection


