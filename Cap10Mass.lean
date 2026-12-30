import Cap10Core

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem cap10_density_int {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ} (hp : Monotone p)
    (hn : ∀ t, 0 ≤ p t) (hb : BddAbove (range p)) :
    Integrable (osc9Density x p) := by
  simpa using cap10_int hx hp hn hb (Pg9.cn 1)

theorem cap10_prob {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ} (hp : Monotone p)
    (hn : ∀ t, 0 ≤ p t) (hb : BddAbove (range p))
    (h : (∫ t, osc9Density x p t) = 1) : IsProbabilityMeasure (osc9Measure x p) := by
  have ht := ofReal_integral_eq_lintegral_ofReal (cap10_density_int hx hp hn hb)
    (ae_of_all _ (cap10_nn x hn))
  rw [h,ENNReal.ofReal_one] at ht
  constructor
  rw [osc9Measure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  exact ht.symm

theorem cap10_kernel {x : ℝ} (hx : 0 ≤ x) :
    (∫ t, osc9Density x (fun _ => 1) t * (millsL t-gaussianOmega (t-x))) = 0 := by
  let p : ℝ → ℝ := fun _ => 1
  let w := osc9Density x p
  let g := fun t => w t*(millsL t-gaussianOmega (t-x))
  have hp : Monotone p := monotone_const
  have hn (t : ℝ) : 0 ≤ p t := zero_le_one
  have hb : BddAbove (range p) := ⟨1,by rintro _ ⟨t,rfl⟩;exact le_rfl⟩
  have hw : Integrable w := cap10_density_int hx hp hn hb
  have hg : Integrable g := cap10_int hx hp hn hb (pg9_L.sub (pg9_shift x))
  have hd (t : ℝ) : HasDerivAt w (-g t) t := by
    have hd' := ((gaussianOmega_deriv t).mul
      ((gaussianPhi_deriv (t-x)).comp t ((hasDerivAt_id' t).sub_const x))).mul_const (1:ℝ)
    change HasDerivAt (fun u => gaussianOmega u * gaussianPhi (u-x) * 1) _ t
    convert hd' using 1
    unfold g w p osc9Density millsL
    simp only [Function.comp_apply,id_eq,Pi.mul_apply]
    rw [← gaussianPhi_mul_omega]
    ring
  have he := integral_eq_zero_of_hasDerivAt_of_integrable (f' := fun t => -g t) hd hg.neg hw
  rw [integral_neg, neg_eq_zero] at he
  exact he

end Selection
