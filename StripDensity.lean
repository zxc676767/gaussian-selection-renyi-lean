import ZoneQTrim

/-! The lag x-t under a normal law truncated above at x.
Explicit antiderivatives yield the first two moments on the positive ray. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set Topology
namespace Selection

def stripD (x t : ℝ) := gaussianPDFReal 0 1 (x-t)

theorem stripD_pos (x t : ℝ) : 0 < stripD x t :=
  gaussianPDFReal_pos _ _ _ one_ne_zero

theorem stripD_deriv (x t : ℝ) :
    HasDerivAt (stripD x) ((x-t)*stripD x t) t := by
  convert (standardPDF_deriv (x-t)).comp t ((hasDerivAt_id' t).const_sub x) using 1
  unfold stripD
  ring

theorem stripPhi_deriv (x t : ℝ) :
    HasDerivAt (fun u => gaussianPhi (x-u)) (-stripD x t) t := by
  convert (gaussianPhi_deriv (x-t)).comp t ((hasDerivAt_id' t).const_sub x) using 1
  unfold stripD
  ring

theorem strip_limit {f : ℝ → ℝ} (x C : ℝ)
    (hp : ∀ t, 0 ≤ f t) (hb : ∀ t, f t ≤ exp (2*(x-t)+C)) (n : ℕ) :
    Tendsto (fun t => t^n*f t) atTop (𝓝 0) := by
  have hu := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).mul_const (exp (2*x+C))
  rw [zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact mul_nonneg (pow_nonneg ht _) (hp t)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left ((hb t).trans (exp_le_exp.mpr (by linarith))) (pow_nonneg ht _)

theorem stripPhi_limit (x : ℝ) :
    Tendsto (fun t => gaussianPhi (x-t)) atTop (𝓝 0) := by
  simpa only [pow_zero,one_mul] using strip_limit (f := fun t => gaussianPhi (x-t)) x 2
    (fun t => (gaussianPhi_pos _).le) (fun t => gaussianPhi_exp_bound _) 0

theorem stripD_limit (x : ℝ) (n : ℕ) :
    Tendsto (fun t => t^n * stripD x t) atTop (𝓝 0) := by
  apply strip_limit x (2+log (gaussianPDFReal 0 1 0)) (fun t => (stripD_pos x t).le)
  intro t
  simpa only [add_assoc] using millsPDF_bound (x-t)

theorem stripD_vanish (x : ℝ) : Tendsto (stripD x) atTop (𝓝 0) := by
  simpa only [pow_zero,one_mul] using stripD_limit x 0

theorem strip_mass (x : ℝ) :
    IntegrableOn (stripD x) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), stripD x t) = gaussianPhi x := by
  have hd (t : ℝ) (_ : t ∈ Ici 0) :
      HasDerivAt (fun u => -gaussianPhi (x-u)) (stripD x t) t := by
    simpa only [neg_neg] using (stripPhi_deriv x t).neg
  have hh (t : ℝ) (_ : t ∈ Ioi 0) := (stripD_pos x t).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hh (stripPhi_limit x).neg,?_⟩
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd hh (stripPhi_limit x).neg

theorem strip_first (x : ℝ) :
    IntegrableOn (fun t => t*stripD x t) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), t*stripD x t) = millsL x * gaussianPhi x := by
  have hd (t : ℝ) (_ : t ∈ Ici 0) :
      HasDerivAt (fun u => -x*gaussianPhi (x-u)-stripD x u) (t*stripD x t) t := by
    convert ((stripPhi_deriv x t).const_mul (-x)).sub (stripD_deriv x t) using 1
    ring
  have hp (t : ℝ) (ht : t ∈ Ioi 0) := mul_nonneg (le_of_lt ht) (stripD_pos x t).le
  have ht := ((stripPhi_limit x).const_mul (-x)).sub (stripD_vanish x)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht,stripD,sub_zero,← gaussianPhi_mul_omega,millsL]
  ring

end Selection
