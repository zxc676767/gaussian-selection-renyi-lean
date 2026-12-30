import Cert8Width
import Cert8Signed

/-! All coefficients are nonnegative, first at the packed degree
and then at every higher degree. -/
noncomputable section
open Polynomial
namespace Selection

theorem cert8_poly_eval (m : ℕ) (xs : List ℤ) (b : ℤ) :
    (cert8Polynomial m xs).eval b =
    (cert8Step (b+1) (b-1) xs).1 * (b+1)^(m-111) := by
  have e := congrArg Prod.fst (cert8_eval (cert8Lin 1 1) (cert8Lin (-1) 1) b xs)
  simp only [cert8Lin,eval_add,eval_mul,eval_C,eval_X,one_mul] at e
  simp only [cert8Polynomial,eval_mul,eval_pow,cert8Lin,eval_add,eval_C,eval_X,one_mul,e]
  rw [add_comm 1,add_comm (-1),sub_eq_add_neg]

theorem cert8_nonnegative (i : Fin 31) (j : ℕ) :
    0 ≤ (cert8Polynomial (cert8Degree i.val) (cert8Long i.val)).coeff j := by
  obtain ⟨hn,hw,_,_,h,ht⟩ := cert8_wide i
  let m := cert8Degree i.val
  let xs := cert8Long i.val
  apply cert8_wide_signs (w := m+639) (n := m+1) _ _ (cert8_width m hn hw) j
  · rw [cert8_poly_eval]
    exact h
  rw [cert8_poly_eval]
  exact ht

theorem cert8_increase {P : ℤ[X]} (hp : ∀ j, 0 ≤ P.coeff j) (k j : ℕ) :
    0 ≤ (P*(cert8Lin 1 1)^k).coeff j := by
  rw [show cert8Lin 1 1 = 1+X by simp [cert8Lin]]
  induction k generalizing j with
  | zero => simpa using hp j
  | succ k ih =>
    rw [pow_succ,← mul_assoc,mul_add,mul_one,coeff_add]
    apply add_nonneg (ih _)
    cases j with
    | zero => rw [coeff_mul_X_zero]
    | succ j => rw [coeff_mul_X];exact ih _

theorem cert8_raised (i : Fin 31) (j : ℕ) :
    0 ≤ (cert8Polynomial 8192 (cert8Long i.val)).coeff j := by
  obtain ⟨_,_,h1,h2,_⟩ := cert8_wide i
  have h := cert8_increase (cert8_nonnegative i) (8192-cert8Degree i.val) j
  unfold cert8Polynomial at h ⊢
  rw [mul_assoc,← pow_add,
    show cert8Degree i.val - 111 + (8192-cert8Degree i.val) = 8192-111 by omega] at h
  exact h

end Selection
