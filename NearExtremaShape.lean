import NearExtremaSplit

/-! The local minimum assertions at fixed support, and an unconditional
description of which repeated-coordinate inequality a maximizing triple
would have to violate. -/
noncomputable section
open Set Real
namespace Selection

def NearMinimumShape {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (positiveMasses p).card ≤ 3 ∧
  (∀ i j, 0 < p i → p i < p j → ¬(MassRepeated p (p i) ∧ MassRepeated p (p j))) ∧
  (∀ i j k, 0 < p i → p i < p j → p j < p k →
      ¬MassRepeated p (p i) ∧ ¬MassRepeated p (p k))

variable {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.near_min_shape (hs : PriceSolution α h p c) (ha : 1 < α)
    (hr : NearExtremaRange α (positiveSupport p).card)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    NearMinimumShape p := by
  obtain ⟨T,η,hf⟩ := hs.affine ha
  refine ⟨hs.near_range ha hr,?_,?_⟩
  · rintro i j hi hij ⟨h1,h2⟩
    have hj := hi.trans hij
    have hl := hs.near_repeat ha hf hm hi hj hij.ne h1
    rcases (hf.stationary j hj).2.1.eq_or_lt with he|he
    · have hu := hs.near_repeat ha hf hm hj hi hij.ne.symm h2
      rw [he] at hu
      exact (not_lt_of_ge hu) (hs.near_top ha hr hf hi (hij.trans_eq he) hl)
    exact (not_lt_of_ge hl) (hs.near_pair ha hr hf hi hij he).1
  intro i j k hi hij hjk
  have hj := hi.trans hij
  have hk := hj.trans hjk
  have ht := (hf.stationary k hk).2.1
  obtain ⟨hl,hmid,hu⟩ := hs.near_pair ha hr hf hi hij (hjk.trans_le ht)
  refine ⟨fun h => (not_lt_of_ge (hs.near_repeat ha hf hm hi hj hij.ne h)) hl,?_⟩
  intro h
  rcases ht.eq_or_lt with he|he
  · have hrep := hs.near_repeat ha hf hm hk hj hjk.ne.symm h
    rw [he] at hrep
    exact (not_lt_of_ge hrep) hu
  exact (not_lt_of_ge hmid.le) (hs.near_pair ha hr hf hj hjk he).1

theorem gaussian_near_min_shape (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : NearExtremaRange α (positiveSupport p).card)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    NearMinimumShape p := by
  obtain ⟨c,hs⟩ := min_solution ha hp he hm
  apply hs.near_min_shape ha hr
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

theorem gaussian_near_min_dimension (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : NearExtremaRange α n)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    NearMinimumShape p :=
  gaussian_near_min_shape ha hp he
    (hr.restrict ha (support_pos hp) (by simpa using (positiveSupport p).card_le_univ)) hm

/-- No second-variation assumption at a maximum is used for the strict
middle sign. The entropy endpoints are handled by the first alternative. -/
theorem gaussian_near_max_sign (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : NearExtremaRange α (positiveSupport p).card)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 ∧
      ((positiveMasses p).card ≤ 1 ∨ ((∀ i, 0 < p i) ∧
        ∃ c T η, PriceSolution α h p c ∧
          AffinePricing (gaussianJ p c) p c (α-1) T η ∧
          ∀ i j k, 0 < p i → p i < p j → p j < p k →
            1 < T*((α-1)*(p j)^(α-1-1)*deriv (gaussianJ p c) (c j)))) := by
  refine ⟨gaussian_near_max_three ha hp he hr hm,?_⟩
  rcases ((entropy_nonneg hp ha).trans_eq he).eq_or_lt with h0|hh
  · exact Or.inl (near_entropy_endpoint ha hp he (Or.inl h0.symm))
  rcases (he.symm.trans_le (entropy_le_log hp ha)).eq_or_lt with hu|hu
  · exact Or.inl (near_entropy_endpoint ha hp he (Or.inr hu))
  obtain ⟨v,hs,hpos⟩ := max_solution ha hh hu hp he hm
  obtain ⟨T,η,hf⟩ := hs.affine ha
  refine Or.inr ⟨hpos,v,T,η,hs,hf,?_⟩
  intro i j k hi hij hjk
  rw [← hs.near_ratio_eq hf (hi.trans hij)]
  exact (hs.near_pair ha hr hf hi hij (hjk.trans_le (hf.stationary k (hpos k)).2.1)).2.1

/-- Conditional only on the exchange inequality for two labels of the
same interior mass at an actual maximum. -/
theorem gaussian_near_max_middle (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : NearExtremaRange α (positiveSupport p).card)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p)
    (hsplit : ∀ c T η, PriceSolution α h p c →
      AffinePricing (gaussianJ p c) p c (α-1) T η →
      ∀ i j k, 0 < p i → p i < p j → p j < p k → MassRepeated p (p j) →
        T*((α-1)*(p j)^(α-1-1)*deriv (gaussianJ p c) (c j)) ≤ 1) :
    ∀ i j k, 0 < p i → p i < p j → p j < p k → ¬ MassRepeated p (p j) := by
  intro i j k hi hij hjk hrep
  rcases (gaussian_near_max_sign ha hp he hr hm).2 with h|⟨_,v,T,η,hs,hf,hl⟩
  · have hi' : p i ∈ positiveMasses p := mem_positiveMasses.mpr ⟨i,hi,rfl⟩
    have hj' : p j ∈ positiveMasses p := mem_positiveMasses.mpr ⟨j,hi.trans hij,rfl⟩
    exact hij.ne (Finset.card_le_one.mp h _ hi' _ hj')
  exact (not_lt_of_ge (hsplit v T η hs hf i j k hi hij hjk hrep)) (hl i j k hi hij hjk)

end Selection
