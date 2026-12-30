import Arc10Value
import StripPanels
import StripCDF

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def quad10R (z : ℂ) := stripL z^3-3*stripL z*(1-stripL z*stripOmega z)+stripOmega z*stripQ z
def quad10Form (a b c d : ℝ) (z : ℂ) :=
  d*quad10R z + a + b*stripL z + c*stripQ z
def quad10F (a b c d t : ℝ) := d*wr9R t+a+b*millsL t+c*millsQ t

theorem quad10_R (t : ℝ) : quad10R t = wr9R t := by
  have he : wr9R t = millsL t^3-3*millsL t*millsV t+gaussianOmega t*millsQ t := by
    rw [wr9R,div_eq_iff (millsL_pos t).ne']
    unfold wr9_r millsQ millsV
    ring
  rw [he,quad10R,strip_L_real,strip_omega_real,strip_Q_real,millsV]
  push_cast
  rfl

theorem quad10_real (a b c d t : ℝ) : quad10Form a b c d t = quad10F a b c d t := by
  rw [quad10Form,quad10_R,strip_L_real,strip_Q_real,quad10F]
  push_cast
  rfl

theorem quad10_diff (a b c d : ℝ) {z : ℂ} (hz : |z.im| ≤ 1.26) :
    DifferentiableAt ℂ (quad10Form a b c d) z := by
  obtain ⟨ho,hl,hq⟩ := strip_ratio_diff hz
  unfold quad10Form quad10R
  fun_prop

theorem quad10_norm {r : ℝ} (hr : 1 ≤ r) {z : ℂ}
    (hl : ‖stripL z‖ ≤ r) (hw : ‖stripOmega z‖ ≤ r) :
    ‖stripQ z‖ ≤ 3*r^2 ∧ ‖quad10R z‖ ≤ 10*r^3 := by
  have h : 0 ≤ r := zero_le_one.trans hr
  have hs := one_le_pow₀ hr (n := 2)
  have hv : ‖1-stripL z*stripOmega z‖ ≤ 2*r^2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul]
    linarith only [hs,mul_le_mul hl hw (norm_nonneg _) h]
  have hq : ‖stripQ z‖ ≤ 3*r^2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_pow]
    linarith only [hv,pow_le_pow_left₀ (norm_nonneg _) hl 2]
  refine ⟨hq,?_⟩
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hl (show (0:ℝ)≤3 by norm_num))
    hv (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul hw hq (norm_nonneg _) h
  unfold quad10R
  apply (norm_add_le _ _).trans
  apply (add_le_add_right (norm_sub_le _ _) _).trans
  simp only [norm_mul,norm_pow,Complex.norm_ofNat]
  linarith only [h1,h2,pow_le_pow_left₀ (norm_nonneg _) hl 3]

end Selection
