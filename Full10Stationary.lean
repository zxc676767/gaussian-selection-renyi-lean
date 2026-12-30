import Full10Paths

/-! Price calibration and stationarity are equivalent. Equal positive
masses are handled separately from the two-pivot curve construction. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {p c d v : Fin n → ℝ} {α h : ℝ}
variable {r : Fin n → Fin n} {i j : Fin n}

theorem full10_tangent (ha : 1 < α) (hp : Law p) (hr : Active p r)
    (hm : Full10Stationary α (entropy α p) p)
    (hc : ∀ u, gaussianFaceCost r p c ≤ gaussianFaceCost r p u)
    (hi : 0 < p i) (hj : 0 < p j) (hne : p i ≠ p j)
    (hd : faceDirection p d) (he : pricePair d (massWeight p α) = 0) :
    pricePair d c = 0 := by
  have he' : ∑ k, (p k)^(α-1)*d k = 0 := by
    simpa only [pricePair,massWeight,mul_comm] using he
  obtain ⟨u,w,hu,hw,_,hf,hf',_⟩ := path_face hp hi hj hne ha hd.2 he' hd.1
  have hv := hf'.self_of_nhds
  rw [hw] at hv
  have hg : Full10Path α (entropy α p) p u d := ⟨hu,hf,hv⟩
  exact neg_eq_zero.mp ((hg.deriv ha hp hr (c := c) hc).unique (hm hg))

theorem full10_face_price (ha : 1 < α) (hp : Law p) (hr : Active p r)
    (hm : Full10Stationary α (entropy α p) p)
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
    have hz := full10_tangent ha hp hr hm hc hi hj hij.ne hd (by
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

theorem full10_face_solution (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : Full10Stationary α h p) :
    ∃ v, PriceSolution α h p v := by
  subst h
  obtain ⟨r,hr⟩ := active_exists hp
  obtain ⟨c,hc⟩ := face_minimum (canonical_scores n).1 (canonical_scores n).2.1 hp hr
  obtain ⟨j,hj,hj'⟩ := Finset.exists_max_image (positiveSupport p) c
    (Finset.card_pos.mp (support_pos hp))
  let v := fun i => c i - c j
  have hv : ∀ u, gaussianFaceCost r p v ≤ gaussianFaceCost r p u := fun u =>
    (gaussian_face_translate hp r c (c j)).trans_le (hc u)
  obtain ⟨η,T,hT,hprice⟩ := full10_face_price ha hp hr hm hv
  exact ⟨v,hp,rfl,⟨j,mem_positiveSupport.mp hj,sub_self _⟩,
    ⟨T,η,hT,fun i hi => ⟨sub_nonpos.mpr (hj' i (mem_positiveSupport.mpr hi)),hprice i hi⟩⟩,
    calibrated_gaussianJ (gaussian_face_mass hr hv)⟩

theorem PriceSolution.full10_stationary (hs : PriceSolution α h p v) (ha : 1 < α) :
    Full10Stationary α h p := by
  intro u d hf
  obtain ⟨r,hr⟩ := active_exists hs.law
  obtain ⟨c,hc⟩ := face_minimum (canonical_scores n).1 (canonical_scores n).2.1 hs.law hr
  obtain ⟨a,he⟩ := gaussian_price_unique hs.law (gaussian_face_mass hr hc) hs.realized
  obtain ⟨T,η,_,hprice⟩ := hs.price
  obtain ⟨hd,hg⟩ := hf.direction ha
  have hx (i) : d i*c i = d i*(η+a) + d i*massWeight p α i*T := by
    rcases (hs.law.1 i).eq_or_lt with hi|hi
    · simp [hd.1 _ hi.symm]
    rw [he i hi,(hprice i hi).2,massWeight]
    ring
  have hz : pricePair d c = 0 := by
    unfold pricePair at hg ⊢
    simp only [hx,Finset.sum_add_distrib,← Finset.sum_mul,hd.2,hg,zero_mul,add_zero]
  have hq := hf.deriv ha hs.law hr (c := c) hc
  rwa [hz,neg_zero] at hq

theorem full10_stationary_iff (ha : 1 < α) (hp : Law p) (he : entropy α p = h) :
    Full10Stationary α h p ↔ ∃ v, PriceSolution α h p v :=
  ⟨full10_face_solution ha hp he,fun ⟨_,hs⟩ => hs.full10_stationary ha⟩

end Selection
