import Run18OfferClass
import Run18OfferPrice
import Rank8Split

/-! Under stationarity the deficit is strictly positive and the
canonical normalization has zero leading offset. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q c v : Fin n → ℝ} {i j k : Fin n} {a h x y : ℝ}

theorem PriceSolution.offer18_gap (hs : PriceSolution a h p v) (ha : 1 < a)
    (H : BandTest18Pair p a h i j) (ht : TwoPattern p 1 m) :
    0 < v i-v j ∧ Offer18Price p v m i (v i-v j) := by
  obtain ⟨hc,he⟩ := H.offer18_class ht
  obtain ⟨r,hr,hr'⟩ := hs.top
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hi := H.pos.trans H.lt
  have hi' : v i = 0 := by
    apply le_antisymm (hv i hi).1
    have hu : p r ≤ p i := by
      by_cases hri : r = i
      · exact (congrArg p hri).le
      exact (H.rest r hri).trans H.lt.le
    exact hr'.symm.trans_le (hs.rank_le ha hr hu)
  refine ⟨sub_pos.mpr (hs.ordered ha H.pos H.lt),hi,hc,hi',?_⟩
  intro k hne hk
  have he' := he k hne hk
  rw [hi',zero_sub,neg_neg]
  exact le_antisymm (hs.rank_le ha hk he'.le) (hs.rank_le ha H.pos he'.ge)

end Selection
