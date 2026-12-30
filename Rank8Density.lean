import Rank8Mean
import TriadMomentsBase

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Selection
variable {n : ℕ}

theorem rank_J (hn : 0 < n) : n * gaussianJ (nearUniform n) 0 0 = 1 := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have h := (mass_law (gaussianSpace n)
    (rule_measurable (fun i => measurable_pi_apply i) (nearUniform n) 0)).2
  rw [Finset.sum_congr rfl (fun i _ => pickMass_gaussianJ (nearUniform_pos hn i) 0)] at h
  simpa using h

theorem rank_K (hn : 0 < n) (t : ℝ) :
    gaussianK (nearUniform n) 0 t = gaussianPhi t ^ n := by
  have he : positiveSupport (nearUniform n) = Finset.univ :=
    Finset.eq_univ_of_forall (fun i => mem_positiveSupport.mpr (nearUniform_pos hn i))
  simp [gaussianK,he]

theorem rank_multiplicity (hn : 0 < n) (t : ℝ) :
    nearDensity (nearUniform n) 0 0 t =
      n * gaussianPhi t ^ (n-1) * gaussianPDFReal 0 1 t := by
  have he : positiveSupport (nearUniform n) = Finset.univ :=
    Finset.eq_univ_of_forall (fun i => mem_positiveSupport.mpr (nearUniform_pos hn i))
  have h := gaussianK_mul_omega (nearUniform_pos hn (⟨0,hn⟩ : Fin n)) 0 t
  simp only [Pi.zero_apply,sub_zero] at h
  rw [Finset.prod_const,Finset.card_erase_of_mem (mem_positiveSupport.mpr (nearUniform_pos hn _)),
    he,Finset.card_univ,Fintype.card_fin] at h
  unfold nearDensity
  rw [neg_zero,sub_zero,h,div_eq_iff (gaussianJ_pos (nearUniform_law hn) _ _).ne']
  linear_combination -gaussianPhi t ^ (n-1) * gaussianPDFReal 0 1 t * rank_J hn

set_option maxHeartbeats 600000 in
theorem rank_primitive (hn : 0 < n) (t : ℝ) :
    (∫ u in Iio t, nearDensity (nearUniform n) 0 0 u) = gaussianPhi t ^ n := by
  have hd (u : ℝ) : HasDerivAt (fun z => gaussianPhi z ^ n)
      (nearDensity (nearUniform n) 0 0 u) u := by
    rw [rank_multiplicity hn]
    exact (gaussianPhi_deriv u).pow n
  have hb : Tendsto gaussianPhi atBot (𝓝 0) := by
    simpa only [Function.comp_def,neg_neg] using
      triad_Phi_neg_limit.comp (show Tendsto (fun x : ℝ => -x) atBot atTop from tendsto_neg_atBot_atTop)
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := t) (fun x _ => hd x)
    (near_mass (nearUniform_law hn) 0 0).1.integrableOn (hb.pow n)
  simpa [integral_Iic_eq_integral_Iio,zero_pow hn.ne'] using h

end Selection
