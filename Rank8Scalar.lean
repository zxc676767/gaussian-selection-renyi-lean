import ThresholdSecant

noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h a T η : ℝ} {i j k : Fin n}

theorem rank_exp_quadratic {x : ℝ} (hx : 0 < x) : 1+x+x^2/2 < exp x := by
  have h : 1+x/2+(x/2)^2/2 ≤ exp (x/2) := by
    linarith only [quadratic_le_exp_of_nonneg (show 0 ≤ x/2 by positivity)]
  have he := pow_le_pow_left₀ (by positivity) h 2
  rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(x/2) = x by push_cast;ring] at he
  linarith only [he,pow_pos hx 3,pow_pos hx 4]

theorem rank_fall_majorant {x : ℝ} (hx : 0 ≤ x) : 1-x ≤ exp (-(x+x^2/2)) := by
  let f := fun t : ℝ => (1-t)*exp (t+t^2/2)
  have hd (t : ℝ) : HasDerivAt f (-(t^2)*exp (t+t^2/2)) t := by
    convert ((hasDerivAt_id' t).const_sub (1:ℝ)).mul
      (((hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 2).div_const 2)).exp) using 1
    ring
  have hm : Antitone f := by
    apply antitone_of_deriv_nonpos fun t => (hd t).differentiableAt
    intro t
    rw [(hd t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (exp_pos _).le
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  simpa [f] using hm hx

theorem rank_fall {e S V : ℝ} (he : 0 < e) (hs : 0 < S) (hb : 0 < β)
    (hc : 9 ≤ β*S^2) (hv : V ≤ S+e/2) : fall e (β*V) < β*S := by
  have hm : e*(β*V) < e*(β*S) + (e*(β*S))^2/2 := by
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ e*β by positivity),
      mul_lt_mul_of_pos_left (show 1 < β*S^2 by linarith) (show 0 < e^2*β by positivity)]
  rw [fall,if_neg he.ne',div_lt_iff₀ he]
  linarith only [(rank_fall_majorant (show 0 ≤ e*(β*S) by positivity)).trans_lt
    (exp_lt_exp.mpr (neg_lt_neg hm))]

theorem rank_rise {d S U : ℝ} (hd : 0 < d) (hs : 0 < S) (hb : 0 < β)
    (hc : 9 ≤ β*S^2) (hu : S ≤ U+d/2) (hq : d/4 ≤ U) : β*S < rise d (β*U) := by
  have hh : S/3 ≤ U := by linarith
  have hp : 0 < U := by linarith
  have hm : 1 ≤ β*U^2 := by
    linarith only [hc,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) hb.le]
  rw [rise,if_neg hd.ne',lt_div_iff₀ hd]
  linarith only [rank_exp_quadratic (show 0 < d*(β*U) by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ d*β by positivity),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ d^2*β by positivity)]

end Selection
