import Triad12Shift
import Triad12Taylor

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

set_option maxHeartbeats 1300000

theorem triad12_el_2 : (9.9:ℝ) ≤ exp 2.3 := by
  have he : (2.71828:ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have ht := mul_le_mul (pow_le_pow_left₀ (by norm_num) he 2)
    (triad12_e_lower (show (0:ℝ) ≤ 0.3 by norm_num))
    (by norm_num [triad12E]) (by positivity)
  rw [← exp_nat_mul,← exp_add,show (↑(2:ℕ):ℝ)*1+0.3 = 2.3 by norm_num] at ht
  exact le_trans (by norm_num [triad12E]) ht

theorem triad12_el_3 : (17.2:ℝ) ≤ exp 2.85 := by
  have he : (2.71828:ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have ht := mul_le_mul (pow_le_pow_left₀ (by norm_num) he 2)
    (triad12_e_lower (show (0:ℝ) ≤ 0.85 by norm_num))
    (by norm_num [triad12E]) (by positivity)
  rw [← exp_nat_mul,← exp_add,show (↑(2:ℕ):ℝ)*1+0.85 = 2.85 by norm_num] at ht
  exact le_trans (by norm_num [triad12E]) ht

theorem triad12_el_4 : (33.1:ℝ) ≤ exp 3.5 := by
  have he : (2.71828:ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have ht := mul_le_mul (pow_le_pow_left₀ (by norm_num) he 3)
    (triad12_e_lower (show (0:ℝ) ≤ 0.5 by norm_num))
    (by norm_num [triad12E]) (by positivity)
  rw [← exp_nat_mul,← exp_add,show (↑(3:ℕ):ℝ)*1+0.5 = 3.5 by norm_num] at ht
  exact le_trans (by norm_num [triad12E]) ht

theorem triad12_el_5 : (121.5:ℝ) ≤ exp 4.8 := by
  have he : (2.71828:ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have ht := mul_le_mul (pow_le_pow_left₀ (by norm_num) he 4)
    (triad12_e_lower (show (0:ℝ) ≤ 0.8 by norm_num))
    (by norm_num [triad12E]) (by positivity)
  rw [← exp_nat_mul,← exp_add,show (↑(4:ℕ):ℝ)*1+0.8 = 4.8 by norm_num] at ht
  exact le_trans (by norm_num [triad12E]) ht

variable {L E U C p q x β b : ℝ}

theorem triad12_chord_cap (hq : 0 < q) (h6 : q ≤ 6) (hb : 0 < β) (hr : β ≤ 0.135)
    (hc : p*(exp q-exp (β*q)) ≤ 2*q+1.1*q^2)
    (hl : L ≤ q) (hE : E ≤ exp L) (hU : 0 < U)
    (h0 : 2*L+1.1*L^2 ≤ U*(E-1-0.23*L))
    (h1 : 2+2.2*L ≤ U*(E-0.23)) (h2 : 1.1 ≤ U*E/2) : p ≤ U := by
  have hz : β*q ≤ 0.135*q := mul_le_mul_of_nonneg_right hr hq.le
  have hv : exp (β*q) ≤ 1+0.23*q := by
    have hh := inter11_exp_upper (mul_pos hb hq).le (by linarith only [h6,hz])
    have hd : 0 < 1-β*q/2 := by linarith only [h6,hz]
    have ht : β*q/(1-β*q/2) ≤ 0.23*q := by
      rw [div_le_iff₀ hd]
      linarith only [hz,hq,mul_le_mul_of_nonneg_right hz hq.le,
        mul_le_mul_of_nonneg_right h6 hq.le]
    linarith only [hh,ht]
  have hd := sub_nonneg.mpr hl
  have ha := mul_le_mul hE (quadratic_le_exp_of_nonneg hd) (by positivity) (exp_pos _).le
  rw [← exp_add,show L+(q-L) = q by ring] at ha
  have he : 0 < exp q-exp (β*q) := sub_pos.mpr (exp_lt_exp.mpr (by linarith only [hz,hq]))
  apply le_of_mul_le_mul_right _ he
  linarith only [hc,h0,mul_le_mul_of_nonneg_right h1 hd,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (q-L)),
    mul_le_mul_of_nonneg_left (sub_le_sub ha hv) hU.le]

theorem triad12_pair_cap (hp : 0 < p) (hx : 0 < x) (hb : 0 < b)
    (hn : b*exp p+b+b*exp (-q) = 1) (hh : b*exp p-b ≤ 0.566*x)
    (hE : E ≤ exp q) (he : 0 < E) (hu : p ≤ U)
    (hc : 0.566*(2+U^2/6+1/E) ≤ C) : p ≤ C*x := by
  have h1 : exp (-q) ≤ 1/E := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le he hE
  have hh' := sub_nonneg.mpr (one_le_exp hp.le)
  have h : p*(exp p+1+exp (-q)) ≤ (2+U^2/6+1/E)*(exp p-1) := by
    linarith only [triad12_bernoulli hp.le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hu 2) hh',
      mul_le_mul_of_nonneg_left (add_one_le_exp p) (show 0 ≤ 1/E by positivity),
      mul_le_mul_of_nonneg_left h1 hp.le]
  linarith only [mul_le_mul_of_nonneg_left h hb.le,congrArg (fun t => p*t) hn,
    mul_le_mul_of_nonneg_right hc hx.le,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ 2+U^2/6+1/E by positivity)]

end Selection
