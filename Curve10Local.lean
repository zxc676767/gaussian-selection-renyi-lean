import PathFace
import VariationFace
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Price calibration for local minima on an entropy fibre of a fixed face.
Every tangent integrates to a two-sided path. A fixed minimizing dual price
majorizes the width along this path, hence annihilates all tangents. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace Selection
variable {n : ℕ} [NeZero n] {p c d : Fin n → ℝ} {α h : ℝ}
variable {r : Fin n → Fin n} {i j : Fin n}

theorem curve10_tangent (ha : 1 < α) (hp : Law p) (hr : Active p r)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = entropy α p ∧ positiveSupport q = positiveSupport p} p)
    (hc : ∀ u, gaussianFaceCost r p c ≤ gaussianFaceCost r p u)
    (hi : 0 < p i) (hj : 0 < p j) (hne : p i ≠ p j)
    (hd : faceDirection p d) (he : pricePair d (massWeight p α) = 0) :
    pricePair d c = 0 := by
  have he' : ∑ k, (p k)^(α-1)*d k = 0 := by
    simpa only [pricePair,massWeight,mul_comm] using he
  obtain ⟨u,w,hu,hw,hu',hf,hf',_⟩ := path_face hp hi hj hne ha hd.2 he' hd.1
  have h0 : gaussianFaceCost r p c ≤ gaussianWidth p := by
    rw [gaussianWidth,width_eq_faceInf (canonical_scores n).1 hp hr]
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨a,rfl⟩
    exact hc a
  have heq : ∀ᶠ q in 𝓝 p, q ∈
      {q | Law q ∧ entropy α q = entropy α p ∧ positiveSupport q = positiveSupport p} →
      gaussianWidth p ≤ gaussianWidth q := eventually_nhdsWithin_iff.mp hm
  have ht : Tendsto u (𝓝 0) (𝓝 p) := by simpa only [hu] using hu'.tendsto
  have hl : IsLocalMax (fun t => pricePair (u t) c) 0 := by
    show ∀ᶠ t in 𝓝 (0:ℝ), pricePair (u t) c ≤ pricePair (u 0) c
    filter_upwards [ht.eventually heq,hf] with t ht' h
    have hh := (h0.trans (ht' h)).trans (width_le_faceCost (canonical_scores n).1 h.1
      (variation_active hr h.2.2) c)
    rw [hu]
    exact (sub_le_sub_iff_left _).mp hh
  have hd' : HasDerivAt (fun t => pricePair (u t) c) (pricePair d c) 0 := by
    have hv := hf'.self_of_nhds
    rw [hw] at hv
    exact HasDerivAt.sum (A := fun k t => u t k * c k) (fun k _ => (hv k).mul_const (c k))
  exact hl.hasDerivAt_eq_zero hd'

theorem curve10_face_price (ha : 1 < α) (hp : Law p) (hr : Active p r)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = entropy α p ∧ positiveSupport q = positiveSupport p} p)
    (hc : ∀ u, gaussianFaceCost r p c ≤ gaussianFaceCost r p u) :
    ∃ η T : ℝ, 0 < T ∧ ∀ k, 0 < p k → c k = η + T*(p k)^(α-1) := by
  by_cases h : ∃ i j, 0 < p i ∧ p i < p j
  · obtain ⟨i,j,hi,hij⟩ := h
    have hj := hi.trans hij
    have hmass := calibrated_gaussianJ (gaussian_face_mass hr hc)
    have hc' : c i < c j := by
      apply lt_of_le_of_ne (gaussian_face_price_le hr hc hi hij.le)
      intro ha'
      exact hij.ne ((hmass i hi).trans ((congrArg (gaussianJ p c) ha').trans (hmass j hj).symm))
    let g := massWeight p α
    have hg : 0 < g j - g i := sub_pos.mpr (rpow_lt_rpow hi.le hij (sub_pos.mpr ha))
    let T := (c j - c i)/(g j-g i)
    refine ⟨c i-T*g i,T,div_pos (sub_pos.mpr hc') hg,?_⟩
    intro k hk
    let a := (g k-g i)/(g j-g i)
    have hd := (activeDifference_direction hk hi).sub_mul (activeDifference_direction hj hi) a
    have hz := curve10_tangent ha hp hr hm hc hi hj hij.ne hd (by
      change pricePair _ g = 0
      rw [pricePair_sub_mul,activeDifference_pair,activeDifference_pair]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hg.ne').symm)
    rw [pricePair_sub_mul,activeDifference_pair,activeDifference_pair,sub_eq_zero] at hz
    change c k = c i - T*g i + T*g k
    have ht : c k-c i = T*(g k-g i) := by
      rw [hz]
      unfold a T
      ring
    linarith only [ht]
  have he (i j) (hi : 0 < p i) : p j ≤ p i := le_of_not_gt fun hlt => h ⟨i,j,hi,hlt⟩
  obtain ⟨i, him⟩ := Finset.card_pos.mp (support_pos hp)
  have hi := mem_positiveSupport.mp him
  refine ⟨c i - (p i)^(α-1), 1, zero_lt_one, ?_⟩
  intro k hk
  have hk' := le_antisymm (he i k hi) (he k i hk)
  have heq : c k = c i := le_antisymm (gaussian_face_price_le hr hc hk hk'.le)
    (gaussian_face_price_le hr hc hi hk'.ge)
  rw [heq, hk', one_mul, sub_add_cancel]

theorem curve10_face_solution (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    ∃ v, PriceSolution α h p v := by
  subst h
  obtain ⟨r,hr⟩ := active_exists hp
  obtain ⟨c,hc⟩ := face_minimum (canonical_scores n).1 (canonical_scores n).2.1 hp hr
  obtain ⟨j,hj,hj'⟩ := Finset.exists_max_image (positiveSupport p) c
    (Finset.card_pos.mp (support_pos hp))
  let v := fun i => c i - c j
  have hv : ∀ u, gaussianFaceCost r p v ≤ gaussianFaceCost r p u := fun u =>
    (gaussian_face_translate hp r c (c j)).trans_le (hc u)
  obtain ⟨η,T,hT,hprice⟩ := curve10_face_price ha hp hr hm hv
  exact ⟨v,hp,rfl,⟨j,mem_positiveSupport.mp hj,sub_self _⟩,
    ⟨T,η,hT,fun i hi => ⟨sub_nonpos.mpr (hj' i (mem_positiveSupport.mpr hi)),hprice i hi⟩⟩,
    calibrated_gaussianJ (gaussian_face_mass hr hv)⟩

end Selection
