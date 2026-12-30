import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The diagonal test in the exponential coordinates of (defects181). -/
noncomputable section
open Real
namespace Selection

def splitDiagonal (β T a M : ℝ) := T*β*a^(β-1) - 1/(a*M)

theorem split_diagonal_at {b M : ℝ} (hb : 0 < b) (hM : 0 < M)
    (β T S z : ℝ) :
    b*S * splitDiagonal β T (b*exp z) M =
      -exp (-((1-β)*z)) * (S*exp (β*(-z))/M - (T*β*b^β)*S) := by
  have he : (b*exp z)^(β-1) = b^β * exp (β*z) / (b*exp z) := by
    rw [rpow_sub_one (mul_pos hb (exp_pos _)).ne', mul_rpow hb.le (exp_pos _).le,
      Real.rpow_def_of_pos (exp_pos z), Real.log_exp, mul_comm β z]
  rw [splitDiagonal, he, show β*(-z) = -(β*z) by ring,
    show -((1-β)*z) = β*z - z by ring, exp_sub, exp_neg]
  field_simp
  ring

theorem split_diagonal_consequence {b S U V m : ℝ}
    (hb : 0 < b) (hs : 0 < S) (hu : 0 < U) (hv : 0 < V) (hm : 0 < m)
    (β T p q r : ℝ)
    (h : 0 ≤ splitDiagonal β T (b*exp p) U * r^2 +
       m * (splitDiagonal β T b S * (-((1+r)/m))^2) +
       splitDiagonal β T (b*exp (-q)) V * 1^2) :
    let Λ := T*β*b^β
    exp ((1-β)*q) * (S*exp (β*q)/V - Λ*S) +
      r^2*exp (-((1-β)*p)) * (S*exp (β*(-p))/U - Λ*S) ≤
      (1+r)^2*(Λ*S-1)/m := by
  have h0 := split_diagonal_at hb hs β T S 0
  simp only [neg_zero, mul_zero,exp_zero,mul_one,div_self hs.ne'] at h0
  have h1 := split_diagonal_at hb hu β T S p
  have h2 := split_diagonal_at hb hv β T S (-q)
  rw [neg_neg, mul_neg, neg_neg] at h2
  have he := mul_nonneg (mul_pos hb hs).le h
  rw [mul_add, mul_add, ← mul_assoc _ _ (r^2), h1, mul_left_comm (b*S) m,
    ← mul_assoc (b*S), h0, ← mul_assoc (b*S), h2] at he
  have heq : m * (-1 * (1 - T*β*b^β*S) * (-((1+r)/m))^2) =
      (1+r)^2*(T*β*b^β*S-1)/m := by
    field_simp
    ring
  rw [heq] at he
  dsimp only
  linarith only [he]

end Selection
