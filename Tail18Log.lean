import Tail18Bound

/-! A logarithmic dimension condition and an exponentially small error.
The mass cutoff is divided by n² to control the entire deleted block. -/
noncomputable section
open Real Set
namespace Selection

def tail18Radius (b : ℝ) := exp (-(1/(25*b)))
def tail18Depth (n : ℕ) (b : ℝ) := 2*log n + 1/(25*b)
def tail18Gap (n : ℕ) (b : ℝ) := 4*tail18Radius b/(b*n)

variable {n j : ℕ} {b : ℝ}

theorem tail18_radius (hb : 0 < b) (hu : b ≤ 1/400) :
    0 < tail18Radius b ∧ 4*tail18Radius b < b := by
  let t := 1/(200*b)
  have ht : 2 ≤ t := by
    rw [show t = 1/(200*b) from rfl,le_div_iff₀ (by positivity)]
    linarith only [hu]
  have hi := add_one_le_exp t
  have hi' : 3 ≤ exp t := by linarith only [ht,hi]
  have hq : exp (1/(25*b)) = (exp t)^8 := by
    rw [← exp_nat_mul]
    congr 1
    unfold t
    push_cast
    ring
  refine ⟨exp_pos _,?_⟩
  rw [tail18Radius,exp_neg,hq,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  have hv : 1/200 ≤ b*exp t := by
    have h : b*t = 1/200 := by unfold t;field_simp;ring
    linarith only [h,hb,mul_le_mul_of_nonneg_left hi hb.le]
  have he := mul_le_mul hv (pow_le_pow_left₀ (by norm_num) hi' 7)
    (by norm_num : (0:ℝ) ≤ 3^7) (by positivity)
  calc
    (4:ℝ) < 1/200 * 3^7 := by norm_num
    _ ≤ b * exp t * (exp t)^7 := he
    _ = b * (exp t)^8 := by ring

theorem tail18_log_scale (hn : 1 < n) (hb : 0 < b)
    (hs : b*(1+log n) ≤ 1/400) :
    b ≤ 1/400 ∧ b*(2+(8/3)*log (2*(n:ℝ))+2*tail18Depth n b) ≤ 1/10 ∧
      (n:ℝ)*exp (-tail18Depth n b) = tail18Radius b/n ∧
      (n:ℝ)*exp (-tail18Depth n b) < 1/2 := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans hn'
  have hu : b ≤ 1/400 := by linarith only [hs,mul_nonneg hb.le (log_nonneg hn'.le)]
  have he : (n:ℝ)*exp (-tail18Depth n b) = tail18Radius b/n := by
    rw [tail18Depth,two_mul,neg_add,neg_add,exp_add,exp_add,exp_neg,exp_log hn0,
      tail18Radius,div_eq_mul_inv]
    field_simp; ring
  refine ⟨hu,?_,he,he.trans_lt ?_⟩
  · have hr : b*(2*(1/(25*b))) = 2/25 := by field_simp; ring
    rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hn0.ne',tail18Depth]
    linarith only [hr,hs,hb,mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) hb.le]
  rw [div_lt_iff₀ hn0]
  linarith only [hn',hu,(tail18_radius hb hu).2]

end Selection

