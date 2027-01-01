import Run18RareTail
import Run18FloorPower

noncomputable section
open Real Set
namespace Selection

def rare18T (b d : ℝ) := -2*b*log d
def rare18Q (b h : ℝ) := 1-exp (-(b*h))

theorem rare18_power {m : ℕ} {x b h : ℝ} (hm : 0 < m) (hb : 0 < b)
    (hx : x ∈ Ioo (0:ℝ) 1) (he : twoPower 1 m (1+b) x = exp ((1-(1+b))*h)) :
    let d := 1-x
    let u := rare18T b d + floor18U m b
    d*floor18A u ≤ rare18Q b h ∧ rare18Q b h ≤ d*(floor18A u + b) := by
  have hd := sub_pos.mpr hx.2
  rw [floor18_expand hm hx,show (1-(1+b))*h = -(b*h) by ring,
    Real.rpow_add hd,Real.rpow_one,Real.rpow_def_of_pos hd,mul_assoc,←exp_add] at he
  have hu : -(rare18T b (1-x)+floor18U m b)/2 = log (1-x)*b + -(b*log m) := by
    unfold rare18T floor18U
    ring
  have hr := floor18_rem hx hb
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hx.1)
  rw [log_inv] at hl
  have ht : -(x*log x) ≤ 1-x := by
    have hh := mul_le_mul_of_nonneg_left hl hx.1.le
    rw [mul_sub,mul_inv_cancel₀ hx.1.ne'] at hh
    linarith only [hh]
  dsimp only
  rw [floor18A,hu,rare18Q]
  constructor
  · linarith only [hr.1,he]
  linarith only [hr.2,he,mul_le_mul_of_nonneg_left ht hb.le]

theorem rare18_charge {b h : ℝ} (hb : 0 < b) (hh : 0 < h) :
    0 < rare18Q b h ∧ b*h/(1+b*h) ≤ rare18Q b h ∧ rare18Q b h ≤ b*h := by
  have hp := mul_pos hb hh
  unfold rare18Q
  refine ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hp)),?_,
    by linarith only [add_one_le_exp (-(b*h))]⟩
  have hk : 1+b*h ≤ exp (b*h) := by linarith only [add_one_le_exp (b*h)]
  rw [exp_neg,div_le_iff₀ (by positivity),sub_mul,inv_mul_eq_div]
  linarith only [(div_le_one (exp_pos (b*h))).mpr hk]

end Selection
