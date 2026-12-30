import Gap8AllShape

/-! The remaining obstruction to two masses at a minimum. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.gap8_min_obstruction (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : α-1 ≤ 1/250)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (h3 : 2 < (positiveMasses u).card) :
    ∃ j, 0 < u j ∧ regFailure u c (α-1) (-c j) := by
  obtain ⟨i,j,k,hj,hjk,hki,hm⟩ := (hs.gap8_all_min_shape ha hr hmin).labels h3
  have hh : α ≤ 1+1/250 := by linarith only [hr]
  rcases hs.reg_obstruction ha (by linarith only [hh]) hj hjk hki hm hmin with h|h
  · exact ⟨j,hj,h⟩
  have hr' : NearExtremaRange α (positiveSupport u).card := Or.inr (Or.inr ⟨hh,by
    have hn := h.1
    omega⟩)
  exact hs.near_min_obstruction ha hr' hmin h3

theorem gaussian_gap8_min_obstruction (ha : 1 < α) (hp : Law u) (he : entropy α u = h)
    (hr : α-1 ≤ 1/250)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} u) :
    (positiveMasses u).card ≤ 2 ∨
      ∃ c, PriceSolution α h u c ∧ ∃ j, 0 < u j ∧ regFailure u c (α-1) (-c j) := by
  rcases le_or_gt (positiveMasses u).card 2 with h|h3
  · exact Or.inl h
  obtain ⟨c,hs⟩ := min_solution ha hp he hm
  refine Or.inr ⟨c,hs,hs.gap8_min_obstruction ha hr ?_ h3⟩
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

end Selection
