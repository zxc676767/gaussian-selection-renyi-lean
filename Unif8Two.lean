import Low8Span
import Unif8Small
import Unif8Log

/-! A dimension-free and entropy-free two-level theorem on a fixed interval. -/
noncomputable section
open Real Set Finset
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h T η p q x y β : ℝ} {i j k : Fin n}

variable [NeZero n]

theorem PriceSolution.unif8_two (hs : PriceSolution α h u c)
    (ha : 1 < α) (hb : α-1 ≤ 1/10^9)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    (positiveMasses u).card ≤ 2 := by
  have hr : α-1 ≤ 1/250 := by linarith only [hb]
  by_contra! h3
  obtain ⟨i,j,k,hj,hjk,hki,hm⟩ := (hs.gap8_all_min_shape ha hr hmin).labels h3
  rcases le_total ((α-1)*(gaussianM u c 0)^2) 0.00002 with hu|hu
  · exact hs.unif8_exclude ha (by linarith only [hb]) hu hj hjk hki hm hmin
  obtain ⟨l,hl,s,hsi,hfail,_⟩ := hs.gap8_min_obstruction ha hr hmin h3
  have hspan := hs.low8_span ha hr hj hjk hki hm l hl
  obtain ⟨h0,h1⟩ := unif8_escape_log (gaussianM_pos hs.law c 0) (sub_pos.mpr ha) hb hu hspan hsi.2.le
  have hv := hs.unif8_barrier h0 hsi.1.le h1
  obtain ⟨_,_,_,hf⟩ := hs.price
  have hm' : 12 ≤ gaussianM u c s :=
    (show 12 ≤ gaussianM u c 0 by linarith only [h0]).trans
      ((gaussianM_increasing hs.law c) hsi.1).le
  have he := gap8_twelve hs.law (fun l h => (hf l h).1) hs.top hsi.1.le hm' hv
  unfold regMargin at hfail
  linarith only [he,hfail,sq_nonneg ((α-1)*(gaussianM u c s)^2-deriv (gaussianM u c) s)]

theorem gaussian_unif8_two (ha : 1 < α) (hb : α-1 ≤ 1/10^9)
    (hp : Law u) (he : entropy α u = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} u) :
    (positiveMasses u).card ≤ 2 := by
  obtain ⟨c,hs⟩ := min_solution ha hp he hm
  apply hs.unif8_two ha hb
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

end Selection
