import MaxOptBox
import MinPricingUnique

noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Selection
variable {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {α h : ℝ}

theorem maxOpt.attain (hl : Law p) (hp : ∀ i, 0 < p i) (hv : maxOpt (p,c)) :
    gaussianWidth p = gaussianFaceCost id p c := by
  have hr : Active p id := ⟨hp,fun _ _ => rfl⟩
  unfold gaussianWidth
  rw [width_eq_faceInf (canonical_scores n).1 hl hr]
  exact IsLeast.csInf_eq ⟨mem_range_self c,by rintro _ ⟨y,rfl⟩; exact hv y⟩

theorem maxOpt.near (hs : PriceSolution α h p c) (hp : ∀ i, 0 < p i)
    {P : (Fin n → ℝ) × (Fin n → ℝ) → Prop} (ho : ∀ᶠ z in 𝓝 (p,c), P z) :
    ∀ᶠ u in 𝓝 p, Law u → ∃ v, maxOpt (u,v) ∧ P (u,v) := by
  let i : Fin n := Classical.arbitrary _
  obtain ⟨O,hO,hopen,hin⟩ := mem_nhds_iff.mp ho
  obtain ⟨S,hS,hbox⟩ := maxOpt_box hp
  let f : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun z => (z.1,fun l => z.2 l - (z.2 i - c i))
  have hf : Continuous f := by unfold f; fun_prop
  let W := f ⁻¹' O ∪ {z : (Fin n → ℝ) × (Fin n → ℝ) | maxOpt z}ᶜ
  have hw : IsOpen W := (hopen.preimage hf).union (maxOpt_closed n).isOpen_compl
  have hall : {p} ×ˢ S ⊆ W := by
    apply prod_subset_iff.mpr
    rintro x hx v _
    have e : x = p := mem_singleton_iff.mp hx
    subst x
    by_cases hv : maxOpt (p,v)
    · left
      have hr : Active p id := ⟨hp,fun _ _ => rfl⟩
      obtain ⟨a,ha⟩ := gaussian_price_unique hs.law (gaussian_face_mass hr hv) hs.realized
      have e : f (p,v) = (p,c) := by
        refine Prod.ext ?_ ?_
        · rfl
        change ∀ l, 0 < p l → v l = c l + a at ha
        funext l
        change v l - (v i - c i) = c l
        rw [ha l (hp l),ha i (hp i)]
        ring
      change f (p,v) ∈ O
      rwa [e]
    exact Or.inr hv
  obtain ⟨A,B,hA,_,hpA,hSB,hAB⟩ := generalized_tube_lemma isCompact_singleton hS hw hall
  filter_upwards [hA.mem_nhds (hpA (mem_singleton _)),hbox] with u hu hu' hl
  obtain ⟨v,hv,hv'⟩ := hu' hl
  have hmem : (u,v) ∈ W := hAB (mk_mem_prod hu (hSB hv))
  refine ⟨(f (u,v)).2,?_,hO (hmem.resolve_right (fun hx => hx hv'))⟩
  intro w
  exact (gaussian_face_translate hl id v (v i-c i)).trans_le (hv' w)

end Selection
