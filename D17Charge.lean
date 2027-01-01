import D17Pack
import D17Scale
import Mid15Closed

noncomputable section
open Complex
namespace Selection

theorem d17_joint (u v : ℝ) :
    d17g (-u) (v-u)*d17g (-v) (u-v) ≤ 1/2 := by
  linarith only [d17_simplex u v, d17_cauchy u v,
    d17_cauchy (-u) (v-u),d17_cauchy (-v) (u-v),
    sq_nonneg (d17g u v),sq_nonneg (d17g (-u) (v-u)-d17g (-v) (u-v))]

theorem d17_energy {a b : ℂ} (hz : Gauss15Zone a b) :
    Real.exp (gauss15Charge a b) ≤ 2 := by
  have h : gauss15Charge a b ≤ Real.log 2 := by
    unfold gauss15Charge
    linarith only [hz.2.2.2,Real.log_two_gt_d9]
  exact (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log (by norm_num))

theorem d17_opp_exp (a b : ℂ) : ‖d17Opp a b‖ ≤
    Real.exp (d17Charge (-a) (b-a)+d17Charge (-b) (a-b)) * (1/2) := by
  have h := mul_le_mul (d17_tilt (-a) (b-a)) (d17_tilt (-b) (a-b))
    (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (d17_g_nonneg _ _))
  rw [mul_mul_mul_comm (Real.exp _),←Real.exp_add,neg_re,neg_re,sub_re,sub_re] at h
  rw [d17Opp,norm_mul]
  exact h.trans (mul_le_mul_of_nonneg_left (d17_joint _ _) (Real.exp_pos _).le)

theorem d17_opp_bound {a b : ℂ} (hz : Gauss15Zone a b) : ‖d17Opp a b‖ ≤ 25 := by
  have h : d17Charge (-a) (b-a)+d17Charge (-b) (a-b) ≤ (5:ℕ)*gauss15Charge a b := by
    simp only [d17Charge,gauss15Charge,neg_im,sub_im]
    norm_num
    linarith only [sq_nonneg (a.im+b.im)]
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_nat_mul] at he
  have hf := he.trans (pow_le_pow_left₀ (Real.exp_pos _).le (d17_energy hz) _)
  linarith only [hf,d17_opp_exp a b]

theorem d17_k_bound (a b : ℂ) :
    ‖d17K a b‖ ≤ Real.exp (gauss15Charge a b)^6*d17g a.re b.re/2 := by
  rw [d17K,norm_mul]
  refine (mul_le_mul (d17_opp_exp a b) (d17_tilt a b) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,←Real.exp_add,←Real.exp_nat_mul]
  have h : d17Charge (-a) (b-a)+d17Charge (-b) (a-b)+d17Charge a b =
      (6:ℕ)*gauss15Charge a b := by
    simp only [d17Charge,gauss15Charge,neg_im,sub_im]
    push_cast
    ring
  rw [h]
  ring

end Selection