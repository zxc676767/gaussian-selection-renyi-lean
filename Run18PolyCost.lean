import Run18PolyFloor

/-! Uniform control of the scaled elementary threshold for b ≤ 0.23. -/
noncomputable section
open Real
namespace Selection
variable {b : ℝ}

theorem poly18_positive (hb : 0 < b) : 0 < poly18Radius b := by
  have hp := peak18_floor_pos
  unfold poly18Radius
  positivity

theorem poly18_constants : peak18Floor ≤ 1.129 ∧ 1/peak18Floor ≤ 0.8865 := by
  have hl : (1.772:ℝ) ≤ √π := (le_sqrt (by norm_num) pi_pos.le).mpr
    (by linarith only [pi_gt_d4])
  have hu : √π ≤ 1.773 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith only [pi_lt_d4]⟩
  unfold peak18Floor
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hl]
  rw [div_div_eq_mul_div]
  linarith only [hu]

theorem poly18_product (hb : 0 < b) (h : b ≤ 0.23) :
    b * poly18Radius b ≤ 1.248 := by
  obtain ⟨hf,hg⟩ := poly18_constants
  have hp := peak18_floor_pos
  have hr : b * (1/(b*peak18Floor)) = 1/peak18Floor := by field_simp
  rw [poly18Radius,mul_add,mul_add,hr]
  have hq := mul_le_mul (pow_le_pow_left₀ hb.le h 2) (pow_le_pow_left₀ hp.le hf 3)
    (by positivity) (by norm_num)
  linarith only [hg,mul_le_mul h hf hp.le (by norm_num),hq]

theorem poly18_prefactor (hb : 0 < b) (h : b ≤ 0.23) :
    poly18Radius b * √(2*π) < exp (1.65+0.23/b) := by
  have hr : √(2*π) ≤ 2.51 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith only [pi_lt_d2]⟩
  have he : 13.7 < exp 2.65 := by
    have h1 : 2.71 ≤ exp 1 := by linarith only [exp_one_gt_d9]
    have h2 : 1.88 ≤ exp 0.65 := by
      have hh := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.65) 4
      norm_num [Finset.sum_range_succ,Nat.factorial] at hh
      linarith only [hh]
    rw [show (2.65:ℝ) = 1+1+0.65 by norm_num,exp_add,exp_add]
    linarith only [mul_le_mul (mul_self_le_mul_self (by norm_num) h1) h2
      (by norm_num) (by positivity)]
  have hl : 0.23/b ≤ exp (0.23/b-1) := by linarith only [add_one_le_exp (0.23/b-1)]
  calc
    _ < 13.7*(0.23/b) := by
      rw [←mul_div_assoc,lt_div_iff₀ hb,mul_comm _ b,←mul_assoc]
      linarith only [mul_le_mul (poly18_product hb h) hr (by positivity) (by norm_num)]
    _ ≤ exp 2.65 * exp (0.23/b-1) := mul_le_mul he.le hl (by positivity) (by positivity)
    _ = exp (1.65+0.23/b) := by rw [←exp_add];congr 1;ring

theorem poly18_log (hb : 0 < b) (h : b ≤ 0.23) :
    b^2 * log (rankElementary (poly18Radius b)) < 0.92 := by
  have ht := poly18_positive hb
  have he : 0 < poly18Radius b * √(2*π) := by positivity
  have hf := log_lt_log he (poly18_prefactor hb h)
  rw [log_exp] at hf
  rw [rankElementary,log_mul he.ne' (exp_pos _).ne',log_exp]
  calc
    _ < b^2 * ((1.65+0.23/b) + (poly18Radius b)^2/2) :=
      mul_lt_mul_of_pos_left (add_lt_add_right hf _) (sq_pos_of_pos hb)
    _ = 1.65*b^2+0.23*b+(b*poly18Radius b)^2/2 := by field_simp;ring
    _ < 0.92 := by
      linarith only [h,pow_le_pow_left₀ hb.le h 2,
        pow_le_pow_left₀ (mul_pos hb ht).le (poly18_product hb h) 2]

end Selection
