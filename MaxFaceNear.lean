import MaxFaceBox
import MinPricingUnique

/-! The graph of minimizing prices, restricted to a fixed support,
is locally stable modulo translation on that support. Inactive prices
are reset to their original values. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {r : Fin n → Fin n} {α h : ℝ}

theorem maxFaceOpt.near_pinned (hs : PriceSolution α h p c) (hr : Active p r)
    {i : Fin n} (hi : 0 < p i)
    {P : (Fin n → ℝ) × (Fin n → ℝ) → Prop} (ho : ∀ᶠ z in 𝓝 (p,c), P z) :
    ∀ᶠ u in 𝓝 p, Law u → positiveSupport u = positiveSupport p →
      ∃ v, maxFaceOpt r (u,v) ∧ P (u,v) ∧ v i = c i ∧ ∀ l, p l = 0 → v l = c l := by
  obtain ⟨O,hO,hopen,hin⟩ := mem_nhds_iff.mp ho
  obtain ⟨S,hS,hbox⟩ := maxFaceOpt_box hr
  let f : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun z => (z.1,fun l => if 0 < p l then z.2 l - (z.2 i - c i) else c l)
  have hf : Continuous f := by
    unfold f
    refine continuous_fst.prod_mk (continuous_pi fun l => ?_)
    by_cases hl : 0 < p l
    · simp only [if_pos hl]
      fun_prop
    simp only [if_neg hl]
    exact continuous_const
  let W := f ⁻¹' O ∪ {z : (Fin n → ℝ) × (Fin n → ℝ) | maxFaceOpt r z}ᶜ
  have hw : IsOpen W := (hopen.preimage hf).union (maxFaceOpt_closed r).isOpen_compl
  have hall : {p} ×ˢ S ⊆ W := by
    apply prod_subset_iff.mpr
    rintro x hx v _
    have e : x = p := mem_singleton_iff.mp hx
    subst x
    by_cases hv : maxFaceOpt r (p,v)
    · left
      obtain ⟨a,ha⟩ := gaussian_price_unique hs.law (gaussian_face_mass hr hv) hs.realized
      have e : f (p,v) = (p,c) := by
        refine Prod.ext rfl ?_
        change ∀ l, 0 < p l → v l = c l + a at ha
        funext l
        change (if 0 < p l then v l - (v i - c i) else c l) = c l
        by_cases hl : 0 < p l
        · rw [if_pos hl,ha l hl,ha i hi]
          ring
        exact if_neg hl
      change f (p,v) ∈ O
      rwa [e]
    exact Or.inr hv
  obtain ⟨A,B,hA,_,hpA,hSB,hAB⟩ := generalized_tube_lemma isCompact_singleton hS hw hall
  filter_upwards [hA.mem_nhds (hpA (mem_singleton _)),hbox] with u hu hu' hl hsup
  obtain ⟨v,hv,hv'⟩ := hu' hl hsup
  have hmem : (u,v) ∈ W := hAB (mk_mem_prod hu (hSB hv))
  refine ⟨(f (u,v)).2,?_,hO (hmem.resolve_right (fun hx => hx hv')),?_,?_⟩
  · have he : gaussianFaceCost r u (f (u,v)).2 = gaussianFaceCost r u v := by
      apply gaussian_face_shift_active hl (variation_active hr hsup) (a := v i - c i)
      intro l hl'
      have hp' : 0 < p l := mem_positiveSupport.mp (hsup ▸ mem_positiveSupport.mpr hl')
      exact if_pos hp'
    exact fun w => he.trans_le (hv' w)
  · simp [f,hi]
  intro l hl'
  simp [f,hl']

theorem maxFaceOpt.near (hs : PriceSolution α h p c) (hr : Active p r)
    {P : (Fin n → ℝ) × (Fin n → ℝ) → Prop} (ho : ∀ᶠ z in 𝓝 (p,c), P z) :
    ∀ᶠ u in 𝓝 p, Law u → positiveSupport u = positiveSupport p →
      ∃ v, maxFaceOpt r (u,v) ∧ P (u,v) := by
  filter_upwards [maxFaceOpt.near_pinned hs hr (hr.1 (Classical.arbitrary _)) ho]
    with u hu hl hsup
  obtain ⟨v,hv,hP,_⟩ := hu hl hsup
  exact ⟨v,hv,hP⟩

end Selection
