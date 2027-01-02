import Run18OfferAttain
import Run18OfferDiff

/-! A sufficient mass-ratio criterion for strict decrease of width
on increasing the number of active tails. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q c v : Fin n → ℝ} {i j k : Fin n} {a h x y : ℝ}

theorem PriceSolution.offer18_width [NeZero n] (hs : PriceSolution a h p v)
    (hv : Offer18Price p v m i x) (hm : 0 < m) (hl : m < l) (hx : 0 < x)
    (hq : Law q) (hj : 0 < q j) (hc : (positiveSupport q).card = 1+l)
    (ht : (1+2*log ((l:ℝ)/m)/x^2)*(1-q j) < 1-p i) :
    gaussianWidth q < gaussianWidth p := by
  obtain ⟨y,hy,he⟩ := dilation18_compare hm hl hx ht
  let c : Fin n → ℝ := fun k => if k = j then 0 else -y
  have hu : Offer18Price q c l j y :=
    ⟨hj,hc,by simp [c],fun k hk _ => if_neg hk⟩
  obtain ⟨r,hr⟩ := active_exists hs.law
  obtain ⟨s,hs'⟩ := active_exists hq
  have hb : gaussianWidth q ≤ gaussianFaceCost s q c :=
    width_le_faceCost (canonical_scores n).1 hq hs' c
  rw [hs.offer18_attain hr]
  apply hb.trans_lt
  rw [← sub_neg,offer18_diff hs.law hq hr hs' hv hu hx.le (hx.trans hy).le]
  exact sub_neg.mpr he

end Selection
