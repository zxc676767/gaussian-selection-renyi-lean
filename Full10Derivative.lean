import Full10Tube

/-! The two face-optimal prices squeeze every difference quotient.
The width derivative exists even when several masses coincide. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {p c d v q : Fin n → ℝ} {r : Fin n → Fin n}

theorem full10_cost_order (hp : Law p) (hq : Law q) (hr : Active p r)
    (hs : positiveSupport q = positiveSupport p) (hc : maxFaceOpt r (p,c))
    (hv : maxFaceOpt r (q,v)) :
    pricePair (q-p) c ≤ gaussianWidth p - gaussianWidth q ∧
    gaussianWidth p - gaussianWidth q ≤ pricePair (q-p) v := by
  have hu := variation_active hr hs
  have h1 : gaussianWidth q ≤ gaussianFaceCost r q c :=
    width_le_faceCost (canonical_scores n).1 hq hu c
  have h2 : gaussianWidth p ≤ gaussianFaceCost r p v :=
    width_le_faceCost (canonical_scores n).1 hp hr v
  have h3 := maxFaceOpt.attain hp hr hc
  have h4 := maxFaceOpt.attain hq hu hv
  simp only [pricePair,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  simp only [gaussianFaceCost,cost] at h1 h2 h3 h4
  constructor <;> linarith only [h1,h2,h3,h4]

omit [NeZero n] in
theorem full10_scaled (p c : Fin n → ℝ) (a : ℝ) :
    pricePair (a • p) c = a*pricePair p c := by
  simp only [pricePair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem full10_sandwich {a b c d t ε : ℝ} (ht : t ≠ 0) (ha : a ≤ d) (hb : d ≤ b)
    (hx : |t⁻¹*a-c| < ε) (hy : |t⁻¹*b-c| < ε) : |(-d)/t- -c| < ε := by
  rw [abs_lt] at hx hy ⊢
  rw [div_eq_inv_mul]
  rcases lt_or_gt_of_ne ht with h|h
  · have hh := inv_nonpos.mpr h.le
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,
      mul_le_mul_of_nonpos_left ha hh,mul_le_mul_of_nonpos_left hb hh]
  have hh := inv_nonneg.mpr h.le
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,
    mul_le_mul_of_nonneg_left ha hh,mul_le_mul_of_nonneg_left hb hh]

theorem full10_path_deriv (hp : Law p) (hr : Active p r)
    (hc : maxFaceOpt r (p,c)) (hd : faceDirection p d) {u : ℝ → Fin n → ℝ}
    (hu : u 0 = p) (hf : ∀ᶠ t in 𝓝 (0:ℝ), Law (u t) ∧ positiveSupport (u t) = positiveSupport p)
    (hder : ∀ i, HasDerivAt (fun t => u t i) (d i) 0) :
    HasDerivAt (fun t => gaussianWidth (u t)) (-pricePair d c) 0 := by
  have htu : Tendsto u (𝓝 (0:ℝ)) (𝓝 p) := by
    rw [← hu]
    exact tendsto_pi_nhds.mpr (fun i => (hder i).continuousAt)
  let δ := fun t : ℝ => t⁻¹ • (u t-p)
  have hδ : Tendsto δ (𝓝[≠] (0:ℝ)) (𝓝 d) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have he : slope (fun t => u t i) 0 = fun t => δ t i := by
      funext t
      simp only [δ,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,slope_def_field,
        sub_zero,div_eq_inv_mul,hu]
    exact he ▸ hasDerivAt_iff_tendsto_slope.mp (hder i)
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  have h0 : Tendsto (fun t => (δ t,c)) (𝓝[≠] (0:ℝ)) (𝓝 (d,c)) :=
    hδ.prod_mk_nhds tendsto_const_nhds
  have h1 : Tendsto (fun t => (δ t,u t)) (𝓝[≠] (0:ℝ)) (𝓝 (d,p)) :=
    hδ.prod_mk_nhds (htu.mono_left nhdsWithin_le_nhds)
  have h2 := (full10_pair_continuous.continuousAt.tendsto.comp h0).eventually
    (Metric.ball_mem_nhds _ hε)
  filter_upwards [h1.eventually (full10_near_pair hp hr hc hd hε),h2,
    hf.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hct hf' ht'
  obtain ⟨v,hv,hvt⟩ := ht hf'.1 hf'.2
  have ha : |pricePair (δ t) c - pricePair d c| < ε := by
    rw [← Real.dist_eq]
    exact hct
  have hb : |pricePair (δ t) v - pricePair d c| < ε := hvt
  unfold δ at ha hb
  rw [full10_scaled] at ha hb
  obtain ⟨hl,hr'⟩ := full10_cost_order hp hf'.1 hr hf'.2 hc hv
  rw [slope_def_field,hu,sub_zero,Real.dist_eq,
    show gaussianWidth (u t)-gaussianWidth p = -(gaussianWidth p-gaussianWidth (u t)) by ring]
  exact full10_sandwich (show t ≠ 0 from ht') hl hr' ha hb

end Selection
