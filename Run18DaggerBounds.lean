import Run18DaggerTangent

noncomputable section
open Real
namespace Selection
variable {z d v : ℝ}

theorem dagger18_three (hv : 1 ≤ v) : 0 < dagger18M 3 v := by
  have hp := zero_lt_one.trans_le hv
  have hl := dagger18_log (by norm_num : (0:ℝ)<4) (show 0 < 1+3*v by positivity)
  have he : log 4 < 7/5 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num,log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  unfold dagger18M
  linarith only [hl,he,sq_nonneg (v-5/4)]

theorem Dagger18Point.bounds (p : Dagger18Point z d) :
    floor18Z < z ∧ z < 3 ∧ 0 < z*d^2 ∧ z*d^2 < 1/4 := by
  have hz := lt_trans (by norm_num : (0:ℝ)<2) p.high
  have hd := p.lower
  have h : 1 ≤ 1+d := by linarith only [hd]
  have he : dagger18M z (1+d) = 0 := by
    rw [dagger18M,add_sub_cancel_left,sub_eq_zero]
    exact p.zero
  refine ⟨?_,?_,by positivity,?_⟩
  · have hh := p.tangent zero_le_one
    rw [dagger18M,show (1:ℝ)-(1+d) = -d by ring,neg_sq,sub_self,zero_pow (by decide),
      add_zero,mul_one] at hh
    have hg : 0 < floor18G z := (by positivity : 0 < z*d^2/2).trans_le hh
    rcases lt_trichotomy z floor18Z with hl|hl|hl
    · exact (hg.not_le (floor18_negative hz hl).le).elim
    · exact (hg.ne' (by rw [hl,floor18_root.2.2])).elim
    exact hl
  · rcases lt_trichotomy z 3 with hl|hl|hl
    · exact hl
    · exact ((dagger18_three h).ne' (hl ▸ he)).elim
    exact ((dagger18_three h).trans (dagger18_mono (by norm_num) hl h)).ne' he |>.elim
  have ha : z*d < 1 := by linarith only [p.critical,hd,mul_pos hz (sq_pos_of_pos hd)]
  linarith only [p.upper,mul_lt_mul_of_pos_right ha hd]

end Selection
