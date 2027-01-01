import Run18Odds
import Rank8Elementary
import Run18Log

/-! Explicit scale and logarithmic cost of the improved odds test. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def peak18Joint (b : ℝ) := max (3*b*peak18Floor + √π/2) (4*√b)
def peak18Cost (b : ℝ) := 2*b^2 + b/4 + (peak18Joint b)^2/2

variable {b : ℝ}

theorem peak18_rescale (hb : 0 < b) : b * peak18Radius b = peak18Joint b := by
  have hp := peak18_floor_pos
  have hr : 1 / peak18Floor = √π/2 := by
    rw [peak18Floor,div_div_eq_mul_div,one_mul]
  have h1 : b * (1/(b*peak18Floor)) = 1/peak18Floor := by
    rw [←mul_div_assoc,mul_div_mul_left _ _ hb.ne']
  have h2 : b / √b = √b := (div_eq_iff (sqrt_pos.mpr hb).ne').mpr (mul_self_sqrt hb.le).symm
  unfold peak18Radius peak18Joint
  rw [mul_max_of_nonneg _ _ hb.le,mul_add,h1,hr,←mul_div_assoc,
    mul_comm b (4:ℝ),mul_div_assoc,h2]
  rw [←mul_assoc,mul_comm b (3:ℝ)]

theorem peak18_joint_scale (hb : 0 < b) (h : b ≤ 0.23) :
    0 < peak18Joint b ∧ peak18Joint b ≤ 1.92 := by
  have hv : peak18Floor ≤ 6/5 := by
    rw [peak18Floor,div_le_iff₀ (by positivity : 0 < √π)]
    have h1 : (5:ℝ)/3 ≤ √π := (le_sqrt (by norm_num) pi_pos.le).mpr
      (by linarith only [pi_gt_three])
    linarith only [h1]
  have ht : √π ≤ 2 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith only [pi_lt_four]⟩
  have hu : √b ≤ 0.48 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith only [h]⟩
  refine ⟨lt_max_of_lt_right (by positivity),max_le ?_ (by linarith only [hu])⟩
  linarith only [mul_le_mul_of_nonneg_left hv hb.le,h,ht]

theorem peak18_cost_le (hb : 0 < b) (h : b ≤ 0.23) : peak18Cost b < 2.01 := by
  obtain ⟨hu,hv⟩ := peak18_joint_scale hb h
  unfold peak18Cost
  nlinarith only [h,mul_self_le_mul_self hb.le h,mul_self_le_mul_self hu.le hv]

theorem peak18_joint_prefactor (hb : 0 < b) (h : b ≤ 0.23) :
    peak18Radius b * √(2*π) < exp (2 + 1/(4*b)) := by
  have hp : √(2*π) ≤ 2.52 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith only [pi_lt_d2]⟩
  have he : (20:ℝ) < exp 3 := by
    rw [show (3:ℝ) = ↑(3 : ℕ) * 1 by norm_num,exp_nat_mul]
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show 2.718 ≤ exp 1 by linarith only [exp_one_gt_d9]) 3
    linarith only [hs]
  have hl : 1/(4*b) ≤ exp (1/(4*b)-1) := by linarith only [add_one_le_exp (1/(4*b)-1)]
  calc
    peak18Radius b * √(2*π) < 5 / b := by
      rw [lt_div_iff₀ hb,mul_comm _ b,←mul_assoc,peak18_rescale hb]
      have hm := mul_le_mul (peak18_joint_scale hb h).2 hp (sqrt_nonneg _) (by norm_num)
      linarith only [hm]
    _ = 20 * (1/(4*b)) := by ring
    _ ≤ 20 * exp (1/(4*b)-1) := mul_le_mul_of_nonneg_left hl (by norm_num)
    _ < exp 3 * exp (1/(4*b)-1) := mul_lt_mul_of_pos_right he (exp_pos _)
    _ = exp (2+1/(4*b)) := by rw [←exp_add];congr 1;ring

end Selection

