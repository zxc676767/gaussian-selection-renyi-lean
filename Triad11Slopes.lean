import Triad11Lift

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a z : ℝ} {f d : ℝ → ℝ}

theorem triad11_ds_cont (hf : DifferentiableAt ℝ f z) (a : ℝ) :
    ContinuousAt (dslope f a) z := by
  rcases eq_or_ne z a with rfl|h
  · exact continuousAt_dslope_same.mpr hf
  exact (continuousAt_dslope_of_ne h).mpr hf.continuousAt

theorem triad11_ds_of_ne (f : ℝ → ℝ) (h : z ≠ a) (ha : f a = 0) :
    dslope f a z = f z / (z-a) := by
  rw [eq_div_iff (sub_ne_zero.mpr h),mul_comm,← smul_eq_mul,sub_smul_dslope,ha,sub_zero]

def triad11D (a : ℝ) (f d : ℝ → ℝ) (z : ℝ) :=
  ((z-a)*d z-f z)/(z-a)^2

def triad11D2 (a : ℝ) (f d e : ℝ → ℝ) (z : ℝ) :=
  ((z-a)^2*e z-2*(z-a)*d z+2*f z)/(z-a)^3

theorem triad11_ds_deriv (h : z ≠ a) (ha : f a = 0) (hd : HasDerivAt f (d z) z) :
    HasDerivAt (dslope f a) (triad11D a f d z) z := by
  have he : dslope f a =ᶠ[𝓝 z] fun u => f u / (u-a) := by
    filter_upwards [(continuousAt_id : ContinuousAt (fun t : ℝ => t) z).eventually_ne h] with u hu
    exact triad11_ds_of_ne f hu ha
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd.div ((hasDerivAt_id' z).sub_const a) (sub_ne_zero.mpr h) using 1
  unfold triad11D
  ring

theorem triad11_ds_second {e : ℝ → ℝ} (h : z ≠ a)
    (hd : HasDerivAt f (d z) z) (he : HasDerivAt d (e z) z) :
    HasDerivAt (triad11D a f d) (triad11D2 a f d e z) z := by
  have hu := (hasDerivAt_id' z).sub_const a
  convert ((hu.mul he).sub hd).div (hu.pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr h)) using 1
  unfold triad11D2
  have hn := sub_ne_zero.mpr h
  field_simp
  ring

theorem triad11_ds_path {t : ℝ}
    (hd : HasDerivAt f (d (t*z)) (t*z)) (h0 : f 0 = 0) :
    HasDerivAt (fun u => u * dslope f 0 (u*z)) (d (t*z)) t := by
  by_cases hz : z = 0
  · subst z
    simp only [mul_zero,dslope_same] at hd ⊢
    rw [hd.deriv]
    simpa using (hasDerivAt_id' t).mul_const (d 0)
  have hf : (fun u => u * dslope f 0 (u*z)) = (fun u => f (u*z) / z) := by
    ext u
    rw [eq_div_iff hz]
    have h := sub_smul_dslope f 0 (u*z)
    rw [sub_zero,h0,sub_zero,smul_eq_mul] at h
    linarith only [h]
  rw [hf]
  convert (hd.comp t ((hasDerivAt_id' t).mul_const z)).div_const z using 1
  field_simp

end Selection
