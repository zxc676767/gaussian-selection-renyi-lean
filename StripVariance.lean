import StripDensity

noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Topology
namespace Selection

theorem strip_variance (x m : ℝ) :
    IntegrableOn (fun t => (t-m)^2*stripD x t) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), (t-m)^2*stripD x t) =
      ((x-m)^2+1)*gaussianPhi x + (x-2*m)*gaussianPDFReal 0 1 x := by
  let F := fun t => -((x-m)^2+1)*gaussianPhi (x-t)+(2*m-x-t)*stripD x t
  have hd (t : ℝ) (_ : t ∈ Ici 0) : HasDerivAt F ((t-m)^2*stripD x t) t := by
    convert ((stripPhi_deriv x t).const_mul (-((x-m)^2+1))).add
      (((hasDerivAt_id' t).const_sub (2*m-x)).mul (stripD_deriv x t)) using 1
    ring
  have hp (t : ℝ) (_ : t ∈ Ioi 0) := mul_nonneg (sq_nonneg (t-m)) (stripD_pos x t).le
  have ht : Tendsto F atTop (𝓝 0) := by
    have h := ((stripPhi_limit x).const_mul (-((x-m)^2+1))).add
      (((stripD_vanish x).const_mul (2*m-x)).sub (stripD_limit x 1))
    simpa only [F,sub_mul,pow_one,mul_zero,sub_zero,add_zero] using h
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht]
  unfold F stripD
  rw [sub_zero]
  ring

theorem strip_centered (x : ℝ) :
    (∫ t in Ioi (0:ℝ), (t-millsL x)^2*stripD x t) =
      millsV x * gaussianPhi x := by
  rw [(strip_variance x _).2,← gaussianPhi_mul_omega,millsV,millsL]
  ring

end Selection
