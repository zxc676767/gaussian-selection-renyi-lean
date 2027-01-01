import Run18RaceLeft

noncomputable section
open Real
namespace Selection

theorem race18_union {m : ℕ} {p q : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 < q) (hh : 2*q ≤ p) (hu : m*q ≤ 1) :
    (m:ℝ)*q^2 ≤ p*(1-(1-p)^m) := by
  have he : (1-p)^m ≤ exp (-((m:ℝ)*(2*q))) := by
    rw [←mul_neg,exp_nat_mul]
    apply pow_le_pow_left₀ (sub_nonneg.mpr hp'.le)
    linarith only [add_one_le_exp (-(2*q)),hh]
  have h : 0 < 1+(m:ℝ)*(2*q) := by positivity
  have hx : 1+(m:ℝ)*(2*q) ≤ exp (m*(2*q)) :=
    by linarith only [add_one_le_exp ((m:ℝ)*(2*q))]
  have h1 := he.trans (show exp (-(m*(2*q))) ≤ 1/(1+(m:ℝ)*(2*q)) by
    rw [exp_neg,←one_div];exact one_div_le_one_div_of_le h hx)
  have hu' : m*q/2 ≤ 1-1/(1+(m:ℝ)*(2*q)) := by
    rw [le_sub_comm,div_le_iff₀ h]
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ m*q by positivity),
      show 0 ≤ m*q by positivity]
  exact le_trans (le_of_eq (by ring : (m:ℝ)*q^2 = 2*q*(m*q/2)))
    (mul_le_mul hh (hu'.trans (sub_le_sub_left h1 _)) (by positivity) hp.le)

theorem race18_probability {m : ℕ} {d : ℝ} (hm : 0 < m) (hd : 0 < d) (hl : m*d ≤ 1)
    (ht : 4 ≤ √(log (m:ℝ)-log d)) :
    let v := √(log (m:ℝ)-log d)-4
    d ≤ gaussianPhi (-v)*(1-(gaussianPhi v)^m) := by
  let t := √(log (m:ℝ)-log d)
  let q := exp (-t^2/2)
  have hp : 0 < (m:ℝ) := by positivity
  have hh : 0 ≤ log (m:ℝ)-log d := by
    by_contra! h
    rw [sqrt_eq_zero_of_nonpos h.le] at ht
    norm_num at ht
  have he : m*q^2 = d := by
    rw [show q^2 = d/m by
      unfold q t
      rw [sq,←exp_add,sq_sqrt hh,show -(log (m:ℝ)-log d)/2 + -(log (m:ℝ)-log d)/2 =
        log d-log m by ring,exp_sub,exp_log hd,exp_log hp],mul_div_cancel₀ _ hp.ne']
  have hu : m*q ≤ 1 := by
    have hq : (m*q)^2 ≤ 1 := by
      rw [mul_pow,sq (m:ℝ),mul_assoc,he]
      exact hl
    nlinarith only [hq]
  have h := race18_union (gaussianPhi_pos (-(t-4))) (gaussianPhi_lt_one _)
    (exp_pos _) (race18_tail ht) hu
  rw [he,show 1-gaussianPhi (-(t-4)) = gaussianPhi (t-4) by
    linarith only [triad_phi_add_neg (t-4)]] at h
  exact h

end Selection
