import Gap8Signs

/-! The shape of both extrema at every finite dimension. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.gap8_min_shape (hs : PriceSolution α h p c) (ha : 1 < α)
    (hr : α-1 ≤ gap8Limit)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    NearMinimumShape p := by
  obtain ⟨T,η,hf⟩ := hs.affine ha
  refine ⟨hs.gap8_three ha hr,?_,?_⟩
  · rintro i j hi hij ⟨h1,h2⟩
    have hj := hi.trans hij
    have hl := hs.near_repeat ha hf hm hi hj hij.ne h1
    rcases (hf.stationary j hj).2.1.eq_or_lt with he|he
    · have hu := hs.near_repeat ha hf hm hj hi hij.ne.symm h2
      rw [he] at hu
      exact (not_lt_of_ge hu) (hs.gap8_top ha hr hf hi (hij.trans_eq he) hl)
    exact (not_lt_of_ge hl) (hs.gap8_pair ha hr hf hi hij he).1
  intro i j k hi hij hjk
  have hj := hi.trans hij
  have hk := hj.trans hjk
  have ht := (hf.stationary k hk).2.1
  obtain ⟨hl,hmid,hu⟩ := hs.gap8_pair ha hr hf hi hij (hjk.trans_le ht)
  refine ⟨fun h => (not_lt_of_ge (hs.near_repeat ha hf hm hi hj hij.ne h)) hl,?_⟩
  intro h
  rcases ht.eq_or_lt with he|he
  · have hrep := hs.near_repeat ha hf hm hk hj hjk.ne.symm h
    rw [he] at hrep
    exact (not_lt_of_ge hrep) hu
  exact (not_lt_of_ge hmid.le) (hs.gap8_pair ha hr hf hj hjk he).1

theorem gaussian_gap8_min_shape (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : α-1 ≤ gap8Limit)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    NearMinimumShape p := by
  obtain ⟨c,hs⟩ := min_solution ha hp he hm
  apply hs.gap8_min_shape ha hr
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

theorem PriceSolution.gap8_max_shape (hs : PriceSolution α h p c) (ha : 1 < α)
    (hr : α-1 ≤ gap8Limit)
    (hm : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    (positiveMasses p).card ≤ 3 ∧
      ∀ i j k, 0 < p i → p i < p j → p j < p k → ¬ MassRepeated p (p j) := by
  obtain ⟨T,η,hf⟩ := hs.affine ha
  refine ⟨hs.gap8_three ha hr,?_⟩
  rintro i j k hi hij hjk ⟨a,b,hab,ha',hb'⟩
  have hia := hij.trans_eq ha'.symm
  have hak := ha'.trans_lt hjk
  have h := gaussian_max_exchange hs ha (hi.trans hia) hf hab (ha'.trans hb'.symm) hak hm
  rw [← hs.near_ratio_eq hf (hi.trans hia)] at h
  exact (not_lt_of_ge h) (hs.gap8_pair ha hr hf hi hia
    (hak.trans_le (hf.stationary k ((hi.trans hia).trans hak)).2.1)).2.1

theorem gaussian_gap8_max_shape (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : α-1 ≤ gap8Limit)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 ∧
      ∀ i j k, 0 < p i → p i < p j → p j < p k → ¬ MassRepeated p (p j) := by
  have hEnd (hu : (positiveMasses p).card ≤ 1) :
      (positiveMasses p).card ≤ 3 ∧
        ∀ i j k, 0 < p i → p i < p j → p j < p k → ¬ MassRepeated p (p j) := by
    refine ⟨by omega,?_⟩
    intro i j k hi hij hjk _
    exact hij.ne (Finset.card_le_one.mp hu _ (mem_positiveMasses.mpr ⟨i,hi,rfl⟩) _
      (mem_positiveMasses.mpr ⟨j,hi.trans hij,rfl⟩))
  rcases ((entropy_nonneg hp ha).trans_eq he).eq_or_lt with h0|hh
  · exact hEnd (near_entropy_endpoint ha hp he (Or.inl h0.symm))
  rcases (he.symm.trans_le (entropy_le_log hp ha)).eq_or_lt with hu|hu
  · exact hEnd (near_entropy_endpoint ha hp he (Or.inr hu))
  obtain ⟨v,hs,_⟩ := max_solution ha hh hu hp he hm
  apply hs.gap8_max_shape ha hr
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMaxOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

end Selection
