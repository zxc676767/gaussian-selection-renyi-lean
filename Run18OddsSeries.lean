import Run18OddsScale
import Run18OddsLaw

/-! Exact small-order expansion of the sufficient dimension bound,
with the logarithmic term and a uniform one-sided remainder. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {b : ℝ}

theorem peak18_small_radius (hb : 0 < b) (h : b ≤ 1/25) :
    peak18Radius b = 6/√π + √π/(2*b) := by
  have hl : 4*√b ≤ √π/2 := by
    have h1 : √b ≤ 1/5 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith only [h]⟩
    have h2 : (8:ℝ)/5 ≤ √π := (le_sqrt (by norm_num) pi_pos.le).mpr
      (by linarith only [pi_gt_three])
    linarith only [h1,h2]
  have hs : 4*√b ≤ 3*b*peak18Floor + √π/2 :=
    hl.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) peak18_floor_pos.le))
  apply mul_left_cancel₀ hb.ne'
  rw [peak18_rescale hb,peak18Joint,max_eq_left hs,peak18Floor]
  field_simp
  ring

theorem peak18_elementary_id (hb : 0 < b) (h : b ≤ 1/25) :
    (peak18Radius b)^2/2 = π/(8*b^2) + 3/b + 18/π ∧
    peak18Radius b * √(2*π) = (√π * √(2*π)/2)*(1+12*b/π)/b := by
  rw [peak18_small_radius hb h]
  constructor
  · rw [add_sq,div_pow,div_pow,sq_sqrt pi_pos.le]
    have he : 2 * (6/√π) * (√π/(2*b)) = 6/b := by field_simp;ring
    rw [he]
    ring
  have he : 6/√π = 6*√π/π := by
    rw [div_eq_div_iff (sqrt_pos.mpr pi_pos).ne' pi_pos.ne',mul_assoc,mul_self_sqrt pi_pos.le]
  rw [he]
  field_simp
  ring

def peak18Origin := 18/π + log (√π * √(2*π)/2)
def peak18Main (b : ℝ) := π/(8*b^2) + 3/b - log b + peak18Origin

theorem peak18_expansion (hb : 0 < b) (h : b ≤ 1/25) :
    log (rankElementary (peak18Radius b)) = peak18Main b + log (1+12*b/π) := by
  obtain ⟨he,hp⟩ := peak18_elementary_id hb h
  have hr : 0 < peak18Radius b := lt_max_of_lt_right (by positivity)
  rw [rankElementary,log_mul (by positivity : peak18Radius b * √(2*π) ≠ 0) (exp_pos _).ne',
    log_exp,he,hp,log_div (by positivity) hb.ne',log_mul (by positivity) (by positivity)]
  unfold peak18Main peak18Origin
  ring

end Selection

