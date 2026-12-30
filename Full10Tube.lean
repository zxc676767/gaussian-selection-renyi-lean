import MaxFaceNear
import PathFace

/-! A compactness argument for the envelope derivative on a fixed
support. No price multiplier equation is assumed. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {p c d v : Fin n → ℝ} {r : Fin n → Fin n}

theorem full10_pair_unique (hp : Law p) (hr : Active p r)
    (hc : maxFaceOpt r (p,c)) (hv : maxFaceOpt r (p,v)) (hd : faceDirection p d) :
    pricePair d v = pricePair d c := by
  obtain ⟨a,ha⟩ := gaussian_price_unique hp (gaussian_face_mass hr hv) (gaussian_face_mass hr hc)
  change ∀ i, 0 < p i → v i = c i + a at ha
  have he (i : Fin n) : d i * v i = d i * c i + d i * a := by
    rcases (hp.1 i).eq_or_lt with h|h
    · simp [hd.1 _ h.symm]
    rw [ha i h,mul_add]
  simp only [pricePair,he,Finset.sum_add_distrib,← Finset.sum_mul,hd.2,zero_mul,add_zero]

omit [NeZero n] in
theorem full10_pair_continuous :
    Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => pricePair z.1 z.2) :=
  continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

theorem full10_near_pair (hp : Law p) (hr : Active p r) (hc : maxFaceOpt r (p,c))
    (hd : faceDirection p d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (d,p),
      Law z.2 → positiveSupport z.2 = positiveSupport p →
      ∃ v, maxFaceOpt r (z.2,v) ∧ |pricePair z.1 v-pricePair d c| < ε := by
  obtain ⟨S,hS,hbox⟩ := maxFaceOpt_box hr
  let Z := ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)
  let W := {z : Z | |pricePair z.1.1 z.2 - pricePair d c| < ε} ∪
    {z : Z | maxFaceOpt r (z.1.2,z.2)}ᶜ
  have hw : IsOpen W := by
    have hclosed : IsClosed {z : Z | maxFaceOpt r (z.1.2,z.2)} :=
      (maxFaceOpt_closed r).preimage
        ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)
    refine IsOpen.union (isOpen_lt ?_ continuous_const) hclosed.isOpen_compl
    exact ((full10_pair_continuous.comp
      ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)).sub continuous_const).abs
  have hall : {(d,p)} ×ˢ S ⊆ W := by
    apply prod_subset_iff.mpr
    rintro z hz w _
    have e : z = (d,p) := mem_singleton_iff.mp hz
    subst z
    by_cases hv : maxFaceOpt r (p,w)
    · left
      change |pricePair d w - pricePair d c| < ε
      rw [full10_pair_unique hp hr hc hv hd,sub_self,abs_zero]
      exact he
    exact Or.inr hv
  obtain ⟨A,B,hA,_,hpA,hSB,hAB⟩ := generalized_tube_lemma isCompact_singleton hS hw hall
  have hf : Tendsto (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2)
      (𝓝 (d,p)) (𝓝 p) := continuous_snd.continuousAt
  filter_upwards [hA.mem_nhds (hpA (mem_singleton _)),hf.eventually hbox] with z hz hz' hl hs
  obtain ⟨v,hv,hv'⟩ := hz' hl hs
  have hmem : (z,v) ∈ W := hAB (mk_mem_prod hz (hSB hv))
  exact ⟨v,hv',hmem.resolve_right (fun hn => hn hv')⟩

end Selection
