import Run18RareHead
import Run18RarePower

noncomputable section
open Real Set
namespace Selection

def rare18Error (b : ℝ) := 2*b*log 4-2*(b*log b)

structure Rare18Level (b h : ℝ) : Prop where
  order : b ∈ Ioc (0:ℝ) 1
  level : h ∈ Ioo (0:ℝ) (log 2)

variable {b h d : ℝ} {m : ℕ}

theorem rare18_range (s : Rare18Level b h) (hd : 0 < d) (hh : d ≤ h)
    (hu : rare18Q b h ≤ d*(floor18A (rare18T b d + floor18U m b)+b)) :
    rare18T b h ≤ rare18T b d ∧ rare18T b d ≤ rare18T b h+rare18Error b := by
  have hb := s.order.1
  have hp := s.level.1
  have ht : 1+b*h ≤ 2 := by
    linarith only [mul_le_of_le_one_left hp.le s.order.2,s.level.2,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he := (rare18_charge hb hp).2.1.trans hu
  have hv : d*(floor18A (rare18T b d + floor18U m b)+b) ≤ d*2 :=
    mul_le_mul_of_nonneg_left (by linarith only [floor18_a_one (rare18T b d + floor18U m b),s.order.2]) hd.le
  have hw := (div_le_iff₀ (show 0 < 1+b*h by positivity)).mp (he.trans hv)
  have hj : b*h ≤ d*4 := by
    linarith only [hw,mul_le_mul_of_nonneg_left ht (show 0 ≤ d*2 by positivity)]
  have hl := log_le_log (mul_pos hb hp) hj
  rw [log_mul hb.ne' hp.ne',log_mul hd.ne' (by norm_num)] at hl
  unfold rare18T rare18Error
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (log_le_log hd hh) hb.le]
  linarith only [mul_le_mul_of_nonneg_left hl hb.le]

end Selection
