import Box8Curve
import Gap9Floor

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.box8_window (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : α-1 ≤ 1/70)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (h3 : 2 < (positiveMasses u).card) :
    let M := gaussianM u c
    1/10^9 < α-1 ∧ M 0 < 130 ∧ NearMinimumShape u ∧
    ∃ j, 0 < u j ∧ ∃ t ∈ Ioo 0 (-c j),
      regMargin M (α-1) t ≤ 0 ∧ 4*(α-1)^2*(M t)^3 ≤ 29 ∧
      M t < 2000000 ∧ t < 4000000 ∧
      (M t < 5 ∨ M t-t < 5/4) ∧ (M t < 4 ∨ M t-t < 5/2) := by
  obtain ⟨hb,h0,_⟩ := hs.box8_interior ha hmin h3
  obtain ⟨j,hj,t,ht,hf,_⟩ := hs.gap9_min_obstruction ha hr hmin h3
  obtain ⟨hc,hs1,hs2,hd,_⟩ := hs.box8_failure hb ht.1.le hf
  refine ⟨hb,h0,hs.gap9_min_shape ha (Or.inl hr) hmin,j,hj,t,ht,hf,hc,hs1,hs2,hd,?_⟩
  by_contra! hh
  obtain ⟨_,_,_,hv⟩ := hs.price
  have he := gap9_four hs.law (fun l hl => (hv l hl).1) hs.top ht.1.le hh.1 hh.2
  unfold regMargin at hf
  linarith only [he,hf,sq_nonneg ((α-1)*(gaussianM u c t)^2-deriv (gaussianM u c) t)]

end Selection
