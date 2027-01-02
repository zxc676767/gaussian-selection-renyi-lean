import Run18WinningBase
import Orbit11Shift

/-! The three-level Gaussian price model. The large offset is zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


def winning18K (j m : ℕ) (d x t : ℝ) :=
  gaussianPhi t^j * gaussianPhi (t+d) * gaussianPhi (t+x)^m

def winning18J (j m : ℕ) (d x w : ℝ) :=
  ∫ t, winning18K j m d x t * gaussianOmega (t-w)

def winning18B (j m : ℕ) (d x : ℝ) :=
  ∫ t, gaussianPDFReal 0 1 t * (gaussianPhi (t-d)^j * gaussianPhi (t-d+x)^m)

theorem winning18_translate (j m : ℕ) (r x w : ℝ) :
    orbit11J j 1 m r x w = winning18J j m (r*x) x w := by
  simp only [winning18J,orbit11J,winning18K,orbit11D,pow_one]

theorem winning18_last (j : ℕ) {m : ℕ} (hm : 0 < m) (r x : ℝ) :
    orbit11C j 1 m r x = winning18V j m (r*x) x := by
  have h := orbit11F_integral j 1 m r 1 x
  rw [one_mul] at h
  rw [orbit11C,h,winning18V]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have hp : gaussianPhi t^m = gaussianPhi t^(m-1)*gaussianPhi t := by
    rw [← pow_succ,Nat.sub_add_cancel hm]
  simp only [orbit11F,orbit11D,one_mul,sub_add_cancel,pow_one,winning18F,hp]
  rw [← gaussianPhi_mul_omega]
  ring

theorem winning18_middle (j m : ℕ) (r x : ℝ) :
    orbit11B j 1 m r x = winning18B j m (r*x) x := by
  rw [orbit11B,orbit11F_integral,winning18B]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [orbit11F,orbit11D,sub_add_cancel,pow_one]
  rw [← gaussianPhi_mul_omega]
  ring

end Selection
