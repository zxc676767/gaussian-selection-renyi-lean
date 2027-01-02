import Run18TraceShannon

/-! An exponential tangent at the Shannon entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p : Fin n → ℝ} {a x : ℝ}

theorem continuity18_identity (ha : 1 < a) (hx : 0 ≤ x) :
    x^a = x * exp ((a-1)*log x) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_rpow (zero_lt_one.trans ha).ne',zero_mul]
  rw [Real.rpow_def_of_pos h]
  rw [show log x*a=log x+(a-1)*log x by ring,exp_add,exp_log h]

theorem continuity18_tangent (ha : 1 < a) (hx : 0 ≤ x) (w : ℝ) :
    x * exp w * ((a-1)*log x - w + 1) ≤ x^a := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((a-1)*log x - w))
    (mul_nonneg hx (exp_pos w).le)
  rwa [mul_assoc x (exp w) (exp _),← exp_add,show w+((a-1)*log x-w)=(a-1)*log x by ring,← continuity18_identity ha hx] at he

theorem continuity18_lower (hp : Law p) (ha : 1 < a) :
    exp (-(a-1)*mix18H p) ≤ ∑ i, p i ^ a := by
  let w := -(a-1)*mix18H p
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => continuity18_tangent ha (hp.1 i) w)
  have he (i : Fin n) :
      p i * exp w * ((a-1)*log (p i) - w + 1) =
        exp w * ((a-1)*(p i*log (p i)) + (1-w)*p i) := by ring
  simp only [he,← Finset.mul_sum, Finset.sum_add_distrib,hp.2,mul_one] at h
  have hw : (a-1)*(∑ i, p i*log (p i)) + (1-w) = 1 := by unfold w mix18H; ring
  rwa [hw,mul_one] at h

end Selection
