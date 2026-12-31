import Anchor11Chord

/-! A near-binary tail forces the two large masses to be close. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles
variable {β p q r : ℝ}

theorem anchor11_exp21 : (13.75:ℝ) ≤ exp (21/8) := by
  have hh : (13.75:ℝ)^8 ≤ exp (21/8)^8 := by
    rw [←exp_nat_mul,show (↑(8:ℕ):ℝ)*(21/8) = (↑(21:ℕ):ℝ)*1 by norm_num,
      exp_nat_mul]
    exact (show (13.75:ℝ)^8 ≤ 2.7182^21 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
  by_contra! hn
  exact not_lt.mpr hh (pow_lt_pow_left₀ hn (exp_pos _).le (by norm_num))

theorem anchor11_exp50 (hu : β ≤ 1/4) (hq : 21/4 ≤ q) : 50*exp (β*q) ≤ exp q := by
  rw [←le_div_iff₀ (exp_pos _),←exp_sub]
  have ht : (50:ℝ)^2 ≤ exp (q-β*q)^2 := by
    refine (show (50:ℝ)^2 ≤ 13.75^3 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) anchor11_exp21 3).trans ?_)
    rw [←exp_nat_mul,←exp_nat_mul]
    apply exp_le_exp.mpr
    norm_num
    linarith only [hq,mul_le_mul_of_nonneg_right hu (show 0 ≤ q by linarith only [hq])]
  by_contra! hn
  exact not_lt.mpr ht (pow_lt_pow_left₀ hn (exp_pos _).le (by norm_num))

theorem anchor11_exp_polynomial (hq : 21/4 ≤ q) :
    2*q+1.1*q^2 ≤ 3.04*0.98*exp (q/2) := by
  have hh : 0 ≤ q/2-21/8 := by linarith only [hq]
  have ht := mul_le_mul anchor11_exp21 (quadratic_le_exp_of_nonneg hh)
    (by positivity) (exp_pos _).le
  rw [←exp_add,show 21/8+(q/2-21/8)=q/2 by ring] at ht
  linarith only [ht,hq,sq_nonneg (q-21/4)]

theorem anchor11_small_gap (hb : 0 < β) (hu : β ≤ 1/4)
    (hp : 0 < p) (hq : 21/4 ≤ q) (h9 : q ≤ 9) (hr : 0 < r)
    (hs : 1-exp (-(β*q)) = r*(exp (β*p)-1))
    (hc : chordF β q + r^2 / chordF β p ≤ (1+r)^2) :
    (exp p-1)^2 * exp q < 11.7 := by
  have h1 := (anchor11_chord hb hu hp (by linarith only [hq]) h9 hr hs hc).trans
    (anchor11_exp_polynomial hq)
  have h2 : p * exp (q/2) ≤ 3.04 := by
    apply le_of_mul_le_mul_right _ (exp_pos (q/2))
    rw [mul_assoc,←exp_add,add_halves]
    linarith only [h1,mul_le_mul_of_nonneg_left (anchor11_exp50 hu hq) hp.le]
  have h3 : p ≤ 2/9 := by
    have hh := anchor11_exp21.trans (exp_le_exp.mpr (show 21/8 ≤ q/2 by linarith only [hq]))
    linarith only [h2,mul_le_mul_of_nonneg_left hh hp.le]
  have h4 : exp p-1 ≤ 1.125*p := by
    refine (inter11_exp_upper hp.le (by linarith only [h3])).trans ?_
    rw [div_le_iff₀ (by linarith only [h3])]
    linarith only [mul_le_mul_of_nonneg_left h3 hp.le]
  have h5 : (exp p-1)*exp (q/2) ≤ 3.42 := by
    linarith only [h2,mul_le_mul_of_nonneg_right h4 (exp_pos (q/2)).le]
  have h6 := pow_le_pow_left₀
    (mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr hp.le)) (exp_pos _).le) h5 2
  rw [mul_pow,show exp (q/2)^2 = exp q by rw [sq,←exp_add,add_halves]] at h6
  linarith only [h6]

end Selection
