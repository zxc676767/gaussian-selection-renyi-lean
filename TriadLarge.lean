import GaussianSlope
import Mathlib.Data.Complex.ExponentialBounds

noncomputable section
open Real Set
namespace Selection

theorem score_gap_quadratic {n : ℕ} {p v : Fin n → ℝ} {α h x y q : ℝ}
    (hs : PriceSolution α h p v) (hx : 0 < x) (hy : 0 < y)
    (he : logGap (gaussianJ p v) (x+y) - logGap (gaussianJ p v) x = q) :
    y^2 ≤ 4*q := by
  let k := logGap (gaussianJ p v)
  have hd (t : ℝ) : HasDerivAt (fun z => k z-z^2/4) (gaussianM p v t-t/2) t := by
    convert (gaussianLogGap_deriv hs.law v t).sub (((hasDerivAt_id' t).pow 2).div_const 4) using 1
    norm_num
    ring
  have hm := monotone_of_deriv_nonneg (f := fun z => k z-z^2/4)
    (fun t => (hd t).differentiableAt) (fun t => by
      rw [(hd t).deriv];exact sub_nonneg.mpr (hs.half_gap t))
  have hg : k x-x^2/4 ≤ k (x+y)-(x+y)^2/4 := hm (by linarith)
  unfold k at hg
  linarith [mul_pos hx hy]

theorem triad_exp_tail {q : ℝ} (hq : 16 ≤ q) :
    201*q^2 < exp (3*q/4) := by
  have h0 : (201:ℝ)*16^2 < exp 12 := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show (2.7:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 12
    rw [← exp_nat_mul] at he
    norm_num at he
    linarith
  have hu : q/16 ≤ exp (3*q/8-6) := by linarith [add_one_le_exp (3*q/8-6)]
  have hp : 0 < q := by linarith
  have hh := mul_lt_mul_of_pos_right h0 (sq_pos_of_pos (div_pos hp (by norm_num : (0:ℝ)<16)))
  have hg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (exp_pos 12).le
  have hz : exp 12 * exp (3*q/8-6)^2 = exp (3*q/4) := by
    rw [← exp_nat_mul,← exp_add]
    congr 1
    push_cast
    ring
  rw [hz] at hg
  linarith only [hh,hg]

theorem triad_large_gap {x y q β d A : ℝ} (hx : 0.1 ≤ x) (hy : 0 < y)
    (hq : 16 ≤ q) (he : y^2 ≤ 4*q) (hb : β ≤ 1/4)
    (hd : 0 < d) (hA : d/√(1+0.54*q) ≤ A) :
    (1+y/x)^2*d < exp ((1-β)*q)*A := by
  have hp : 0 < q := by linarith
  have ht : y/x ≤ 10*y := by
    rw [div_le_iff₀ (by linarith : 0 < x)]
    nlinarith
  have hw := pow_le_pow_left₀ (div_nonneg hy.le (by linarith : 0 ≤ x)) ht 2
  have hh : (1+y/x)^2 ≤ 801*q := by nlinarith [sq_nonneg (1-y/x)]
  have hl : √(1+0.54*q) ≤ q/4 :=
    (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  have hk : 0 < √(1+0.54*q) := by positivity
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hA (exp_pos _).le)
  rw [← mul_div_assoc,lt_div_iff₀ hk,mul_right_comm]
  apply mul_lt_mul_of_pos_right _ hd
  refine (mul_le_mul hh hl hk.le (by positivity)).trans_lt ?_
  refine lt_of_le_of_lt ?_ ((triad_exp_tail hq).trans_le (exp_le_exp.mpr ?_))
  · nlinarith
  · nlinarith

end Selection
