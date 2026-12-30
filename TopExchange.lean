import TopArc
import TopSlope
import MaxTouch
import TopDirection
import MaxOptNear
import MaxFaceNear

/-! A maximum on the positive face cannot violate the exchange inequality on
a whole punctured half-arc. No derivative of an optimal price is used. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Selection
variable {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {α h : ℝ}

theorem top_arc_impossible {i j k : Fin n} (hs : PriceSolution α h p c)
    (ha : 1 < α) (hi : 0 < p i) (hij : i ≠ j) (he : p i = p j) (hk' : 0 < p k) (hk : p k < p i)
    (hm : IsLocalMaxOn gaussianWidth {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (hb : ∀ᶠ z : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (p,c),
      let u := z.1
      let v := z.2
      (∀ l, 0 < p l → u l = gaussianJ p v (v l)) → u j < u i →
      (v i-v j)*((u i)^(α-1)-(u k)^(α-1)) < (v i-v k)*((u i)^(α-1)-(u j)^(α-1))) :
    False := by
  have hik : i ≠ k := fun h => hk.ne.symm (congrArg p h)
  have hjk : j ≠ k := fun h => hk.ne.symm (he.trans (congrArg p h))
  obtain ⟨r,hr⟩ := active_exists hs.law
  obtain ⟨u,w,h0,hc,he',hord⟩ := top_arc hs.law hi ha hij he hk' hk
  have hf : ∀ᶠ t in 𝓝 (0:ℝ), Law (u t) ∧ entropy α (u t) = h ∧ Active (u t) r := by
    filter_upwards [he'] with t ht
    exact ⟨ht.1,ht.2.1.trans hs.level,variation_active hr ht.2.2.1⟩
  have hf' : ∀ᶠ t in 𝓝 (0:ℝ), ∀ᶠ y in 𝓝 t, Law (u y) ∧ entropy α (u y) = h ∧
      Active (u y) r := eventually_eventually_nhds.mpr hf
  have hm' : ∀ᶠ q in 𝓝 p, q ∈ {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} →
      gaussianWidth q ≤ gaussianWidth p := eventually_nhdsWithin_iff.mp hm
  have hu0 : Tendsto u (𝓝 (0:ℝ)) (𝓝 p) := by rw [← h0]; exact hc.tendsto
  apply max_arc_support (f := fun y => gaussianWidth (u y))
  · filter_upwards [he',hf,hf',hu0.eventually hm'] with t ht ht' hnear hmax
    refine ⟨?_,by rw [h0]; exact hmax ⟨ht'.1,ht'.2.1,ht.2.2.1⟩⟩
    have hu : ContinuousAt u t := continuousAt_pi.mpr fun l =>
      (ht.2.2.2.1 l).continuousAt
    exact (gaussianWidth_continuous n (u t) ht'.1).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu,hnear.mono fun _ h => h.1⟩)
  have hopt := maxFaceOpt.near hs hr hb
  have hopt' := hu0.eventually hopt
  have hopt'' := hopt'.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [he'.filter_mono nhdsWithin_le_nhds,hf.filter_mono nhdsWithin_le_nhds,
      hf'.filter_mono nhdsWithin_le_nhds,hord,hopt''] with t ht ht' hnear hlt hv
  obtain ⟨v,hv,hb'⟩ := hv ht.1 ht.2.2.1
  have hv' : ∀ l, 0 < p l → u t l = gaussianJ p v (v l) := by
    intro l hl
    have hl' : 0 < u t l := mem_positiveSupport.mp (ht.2.2.1.symm ▸ mem_positiveSupport.mpr hl)
    have heq := congrFun (gaussian_face_mass ht'.2.2 hv) l
    rw [pickMass_gaussianJ hl'] at heq
    unfold gaussianJ gaussianK at heq ⊢
    rw [ht.2.2.1] at heq
    exact heq.symm
  obtain ⟨hd,hj,hz⟩ := ht.2.2.2
  obtain ⟨d,hd',hdpos⟩ := top_direction (h := h) r ha hij hik hjk
    (hnear.mono fun _ h => ⟨h.1,h.2.1⟩) hd hj hz hlt.2 (hb' hv' hlt.1)
  refine ⟨fun y => gaussianFaceCost r (u y) v,d,
    (maxFaceOpt.attain ht.1 ht'.2.2 hv).symm,?_,hd',hdpos⟩
  filter_upwards [hnear] with y hy
  exact width_le_faceCost (canonical_scores n).1 hy.1 hy.2.2 v

theorem gaussian_top_exchange {T η : ℝ} {i j k : Fin n}
    (hs : PriceSolution α h p c) (ha : 1 < α) (hi : 0 < p i)
    (hf : AffinePricing (gaussianJ p c) p c (α-1) T η)
    (hij : i ≠ j) (he : p i = p j) (hk' : 0 < p k) (hk : p k < p i)
    (hm : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    T*((α-1)*(p i)^(α-1-1)*deriv (gaussianJ p c) (c i)) ≤ 1 := by
  by_contra! hbad
  exact top_arc_impossible hs ha hi hij he hk' hk hm (top_slope_bound hs ha hi hf he hk' hk hbad)

end Selection
