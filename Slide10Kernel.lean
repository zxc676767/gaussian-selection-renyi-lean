import Cap10Core

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def slide10H (x t : ℝ) := -osc9Z x t
def slide10W (x t : ℝ) := gaussianOmega (t-x)
def slide10U (x k s t : ℝ) := k*(slide10H (x+s) t-slide10H x t)
def slide10G (x k s t : ℝ) := var9Weight 1 (slide10U x k s t)
def slide10Weight (x k K s t : ℝ) := slide10G x k s t*(1+s*K*slide10H (x+s) t)
def slide10Speed (x k K s t : ℝ) :=
  var9Speed 1 (slide10U x k s t) * (k * slide10W (x+s) t) * (1+s*K*slide10H (x+s) t) +
    slide10G x k s t * (K*slide10H (x+s) t+s*K*slide10W (x+s) t)

theorem slide10_h (x : ℝ) : Pg9 (slide10H x) := by
  simpa [slide10H,Pi.sub_def] using (Pg9.cn 0).sub (pg9_Z x)

theorem slide10_pos (x t : ℝ) : 0 ≤ slide10H x t :=
  neg_nonneg.mpr (log_nonpos (gaussianPhi_pos _).le (gaussianPhi_le_one _))

theorem slide10_mono (t : ℝ) : Monotone (fun x => slide10H x t) := by
  intro x y h
  exact neg_le_neg (log_le_log (gaussianPhi_pos _)
    (gaussianPhi_strict.monotone (sub_le_sub_left h t)))

theorem slide10_hd (x s t : ℝ) :
    HasDerivAt (fun u => slide10H (x+u) t) (slide10W (x+s) t) s := by
  have hd := ((osc9_zdiff 0 (t-(x+s))).comp s
    (((hasDerivAt_id' s).const_add x).const_sub t)).neg
  simpa only [slide10H,osc9Z,slide10W,Function.comp_def,sub_zero,mul_neg,mul_one,neg_neg] using hd

theorem slide10_deriv (x k K s t : ℝ) :
    HasDerivAt (fun u => slide10Weight x k K u t) (slide10Speed x k K s t) s := by
  have hd := slide10_hd x s t
  have hu := ((hd.sub_const (slide10H x t)).const_mul k)
  have hv := (var9_derivative 1 (slide10U x k s t)).comp s hu
  have hd' := ((((hasDerivAt_id' s).mul_const K).mul hd).const_add 1)
  simpa only [slide10Weight,slide10G,slide10U,slide10Speed,one_mul,Function.comp_def]
    using hv.mul hd'

theorem slide10_zero (x k K t : ℝ) : slide10Weight x k K 0 t = 1 := by
  simp [slide10Weight,slide10G,slide10U,var9Weight]

theorem slide10_speed (x k K t : ℝ) :
    slide10Speed x k K 0 t = -(k*slide10W x t-K*slide10H x t) := by
  simp [slide10Speed,slide10G,slide10U,var9Weight,var9Speed]
  ring

end Selection
