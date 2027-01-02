import Run18ExchangeRateLaw
import Run18ExchangeRateValues
import Run18ExchangeRateBarrier
import Run18OfferExclude

/-! An exact necessary inequality for a minimizing two-block law
tested against any larger two-block support at fixed entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q : Fin n → ℝ} {a b c d s r t u z w : ℝ}

theorem exchangerate18_obstruction [NeZero n] {i j k w : Fin n}
    (hp : Law p) (he : entropy a p = b) (ha : 1 < a)
    (H : BandTest18Pair p a b i j) (ht : TwoPattern p 1 m) (hm : 0 < m) (hl : m < l)
    (hq : Law q) (hf : entropy a q = b)
    (K : BandTest18Pair q a b k w) (hu : TwoPattern q 1 l)
    (ho : IsMinOn gaussianWidth {v | Law v ∧ entropy a v = b} p) :
    ∃ v, PriceSolution a b p v ∧ 0 < v i-v j ∧
      1-p i ≤ (1+2*log ((l:ℝ)/m)/(v i-v j)^2)*(1-q k) ∧
      (v i-v j)^2+2*log ((l:ℝ)/m) ≤ 2*exchangerate18C a (log (q k/q w)) := by
  obtain ⟨v,hs,hx,hc⟩ := offer18_exclude hp he ha H ht hm hl hq hf
    (K.pos.trans K.lt) hu.support_card ho
  obtain ⟨hr,hd⟩ := exchangerate18_law hm hl ha hp hq (he.trans hf.symm)
    (H.exchangerate18_values ht) (K.exchangerate18_values hu)
  exact ⟨v,hs,hx,hc,exchangerate18_barrier hx (sub_lt_sub_left hd 1) hr hc⟩

end Selection
