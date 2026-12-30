import EdgeActual

noncomputable section
open Real
namespace Selection

def edgeH (q : ℝ) := max (q+7.51) (40/9*(q-7.5))

theorem edge_H_base {q : ℝ} (hq : 10.5 ≤ q) (hu : q ≤ 20) :
    0.102 * edgeH q ≤ exp (0.1*q)-1 := by
  have h1 : 2.85 ≤ exp 1.05 := by
    have ht := mul_le_mul exp_one_gt_d9.le (add_one_le_exp 0.05) (by norm_num) (exp_pos _).le
    rw [← exp_add] at ht
    norm_num at ht
    linarith
  have h2 : 4.48 ≤ exp 1.5 := by
    have h := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3
    rw [← exp_nat_mul] at h
    have he : exp 1.5 ^2 = exp 3 := by rw [← exp_nat_mul]; norm_num
    norm_num at h
    nlinarith only [h,he,exp_pos 1.5]
  unfold edgeH
  rcases max_choice (q+7.51) (40/9*(q-7.5)) with e|e <;> rw [e]
  · have h := mul_le_mul h1 (add_one_le_exp (0.1*q-1.05)) (by linarith) (exp_pos _).le
    rw [← exp_add,add_sub_cancel] at h
    linarith only [h,hq]
  have h := mul_le_mul h2 (add_one_le_exp (0.1*q-1.5)) (by linarith) (exp_pos _).le
  rw [← exp_add,add_sub_cancel] at h
  linarith only [h,hu]

theorem edge_H_strong {q β : ℝ} (hq : 10.5 ≤ q) (hu : q ≤ 20) (hb : 0.1 ≤ β) :
    1.02 * β * edgeH q ≤ exp (β*q)-1 := by
  have ht := edge_H_base hq hu
  have hr : 1.02*edgeH q ≤ exp (0.1*q)*q := by
    linarith only [ht,mul_le_mul_of_nonneg_left hq (exp_pos (0.1*q)).le,exp_pos (0.1*q)]
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (β*q-0.1*q)) (exp_pos (0.1*q)).le
  rw [← exp_add,add_sub_cancel] at hh
  linarith only [ht,hh,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hb)]

theorem edge_H_cube {q a L r : ℝ} (hq : a ≤ q) (hq' : 0 ≤ q)
    (h1 : a+7.51 ≤ L) (h2 : 40/9*(a-7.5) ≤ L) (hl : 14 ≤ L)
    (hr : 0 < r) (ha : r*L^3 < 0.05*exp a) :
    r*(edgeH q)^3 < 0.05*exp q := by
  have hd := sub_nonneg.mpr hq
  have h : edgeH q ≤ L*exp ((q-a)/3) := by
    have h0 := mul_le_mul_of_nonneg_left (add_one_le_exp ((q-a)/3)) (show 0 ≤ L by linarith)
    have ht := mul_le_mul_of_nonneg_right hl hd
    apply max_le <;> linarith only [h0,ht,h1,h2,hq]
  have hn : 0 ≤ edgeH q := le_trans (by linarith : 0 ≤ q+7.51) (le_max_left _ _)
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn h 3) hr.le
  rw [mul_pow,← exp_nat_mul,← mul_assoc] at ht
  apply lt_of_le_of_lt ht
  have hw := mul_lt_mul_of_pos_right ha (exp_pos (↑(3:ℕ)*((q-a)/3)))
  rw [mul_assoc (0.05:ℝ),← exp_add] at hw
  push_cast at hw ⊢
  rw [show a+3*((q-a)/3) = q by ring] at hw
  exact hw

theorem edge_H_control {q : ℝ} (hq : 10.5 ≤ q) :
    0.25*(edgeH q)^3 < 0.05*exp q ∧ (11.58 ≤ q → 0.55*(edgeH q)^3 < 0.05*exp q) := by
  have h : (2.71:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  constructor
  · apply edge_H_cube (L := 18.1) hq (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have ht := mul_le_mul (pow_le_pow_left₀ (by norm_num) h 10)
      (add_one_le_exp 0.5) (by norm_num) (by positivity)
    rw [← exp_nat_mul,← exp_add,show ↑(10:ℕ)*(1:ℝ)+0.5=10.5 by norm_num] at ht
    linarith only [ht]
  intro hl
  apply edge_H_cube (L := 19.1) hl (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht := mul_le_mul (pow_le_pow_left₀ (by norm_num) h 11)
    (add_one_le_exp 0.58) (by norm_num) (by positivity)
  rw [← exp_nat_mul,← exp_add,show ↑(11:ℕ)*(1:ℝ)+0.58=11.58 by norm_num] at ht
  linarith only [ht]

end Selection
