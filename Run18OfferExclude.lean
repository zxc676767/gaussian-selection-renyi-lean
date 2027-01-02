import Run18OfferWidth
import Run18OfferGap

/-! An exclusion test against an arbitrary feasible competitor with
larger support. Its remaining masses need not be equal. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q c v : Fin n → ℝ} {i j k : Fin n} {a h x y : ℝ}

variable [NeZero n]

theorem offer18_exclude (hp : Law p) (he : entropy a p = h) (ha : 1 < a)
    (H : BandTest18Pair p a h i j) (ht : TwoPattern p 1 m) (hm : 0 < m) (hl : m < l)
    (hq : Law q) (hf : entropy a q = h) (hk : 0 < q k)
    (hc : (positiveSupport q).card = 1+l)
    (ho : IsMinOn gaussianWidth {r | Law r ∧ entropy a r = h} p) :
    ∃ v, PriceSolution a h p v ∧ 0 < v i-v j ∧
      1-p i ≤ (1+2*log ((l:ℝ)/m)/(v i-v j)^2)*(1-q k) := by
  obtain ⟨v,hs⟩ := min_solution ha hp he ho
  obtain ⟨hx,hv⟩ := hs.offer18_gap ha H ht
  refine ⟨v,hs,hx,?_⟩
  exact le_of_not_gt fun hlt =>
    (hs.offer18_width hv hm hl hx hq hk hc hlt).not_le (isMinOn_iff.mp ho q ⟨hq,hf⟩)

end Selection
