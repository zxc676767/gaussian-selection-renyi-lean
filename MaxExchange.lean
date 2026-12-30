import MaxImpossible
import MaxSlopeFace

/-! Necessary exchange inequality at a repeated, non-top mass of a
Gaussian maximum on its support face. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Selection
variable {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {α h : ℝ}

theorem gaussian_max_exchange {T η : ℝ} {i j k : Fin n}
    (hs : PriceSolution α h p c) (ha : 1 < α) (hi : 0 < p i)
    (hf : AffinePricing (gaussianJ p c) p c (α-1) T η)
    (hij : i ≠ j) (he : p i = p j) (hk : p i < p k)
    (hm : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    T*((α-1)*(p i)^(α-1-1)*deriv (gaussianJ p c) (c i)) ≤ 1 := by
  by_contra! hbad
  exact max_arc_impossible hs ha hi hij he hk hm (max_face_slope_bound hs ha hi hf he hk hbad)

theorem PriceSolution.near_max_shape (hs : PriceSolution α h p c) (ha : 1 < α)
    (hr : NearExtremaRange α (positiveSupport p).card)
    (hm : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    (positiveMasses p).card ≤ 3 ∧
      ∀ i j k, 0 < p i → p i < p j → p j < p k → ¬ MassRepeated p (p j) := by
  obtain ⟨T,η,hf⟩ := hs.affine ha
  refine ⟨hs.near_range ha hr,?_⟩
  rintro i j k hi hij hjk ⟨a,b,hab,ha',hb'⟩
  have hia := hij.trans_eq ha'.symm
  have hak := ha'.trans_lt hjk
  have h := gaussian_max_exchange hs ha (hi.trans hia) hf hab (ha'.trans hb'.symm) hak hm
  rw [← hs.near_ratio_eq hf (hi.trans hia)] at h
  exact (not_lt_of_ge h) (hs.near_pair ha hr hf hi hia
    (hak.trans_le (hf.stationary k ((hi.trans hia).trans hak)).2.1)).2.1

theorem gaussian_near_max_shape (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : NearExtremaRange α (positiveSupport p).card)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 ∧
      ∀ i j k, 0 < p i → p i < p j → p j < p k → ¬ MassRepeated p (p j) := by
  obtain ⟨ht,h⟩ := gaussian_near_max_sign ha hp he hr hm
  refine ⟨ht,?_⟩
  rintro i j k hi hij hjk ⟨a,b,hab,ha',hb'⟩
  rcases h with h|⟨hpos,v,T,η,hs,hf,hl⟩
  · have hi' : p i ∈ positiveMasses p := mem_positiveMasses.mpr ⟨i,hi,rfl⟩
    have hj' : p j ∈ positiveMasses p := mem_positiveMasses.mpr ⟨j,hi.trans hij,rfl⟩
    exact hij.ne (Finset.card_le_one.mp h _ hi' _ hj')
  have hak := ha'.trans_lt hjk
  have hm' : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMaxOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  exact (not_lt_of_ge (gaussian_max_exchange hs ha (hpos a) hf hab (ha'.trans hb'.symm) hak hm'))
    (hl i a k hi (hij.trans_eq ha'.symm) hak)

end Selection
