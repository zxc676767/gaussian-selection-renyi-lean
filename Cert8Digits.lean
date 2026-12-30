import Cert8Run
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Soundness of the radix test, including the zero suffix.
Reading one digit is enough to exclude a signed carry. -/
noncomputable section
open Polynomial
namespace Selection

theorem cert8_shift (n x : ℕ) (h : cert8Pos n x = true) :
    x % cert8B < cert8B/2 ∧ cert8Pos (n-1) (x / cert8B) = true := by
  cases n with
  | zero =>
    simp only [cert8Pos,beq_iff_eq] at h
    subst x
    norm_num [cert8Pos,cert8B]
  | succ n => simpa only [cert8Pos,Bool.and_eq_true,decide_eq_true_eq] using h

set_option exponentiation.threshold 1024 in
theorem cert8_digit {x y a : ℤ} (hn : 0 ≤ x) (h : x = y*cert8B+a)
    (ha : |a| ≤ 2^480) (hm : x.toNat % cert8B < cert8B/2) :
    0 ≤ a ∧ 0 ≤ y ∧ x.toNat / cert8B = y.toNat := by
  rw [abs_le] at ha
  norm_num [cert8B] at h hm ⊢
  omega

theorem cert8_signs {n : ℕ} {P : ℤ[X]} (h : 0 ≤ P.eval (cert8B:ℤ))
    (hp : cert8Pos n (P.eval (cert8B:ℤ)).toNat = true)
    (hb : ∀ j, |P.coeff j| ≤ 2^480) (i : ℕ) : 0 ≤ P.coeff i := by
  induction i generalizing n P with
  | zero =>
    have e := congrArg (eval (cert8B : ℤ)) (divX_mul_X_add P).symm
    rw [eval_add,eval_mul,eval_X,eval_C] at e
    exact (cert8_digit h e (hb 0) (cert8_shift _ _ hp).1).1
  | succ i ih =>
    have e := congrArg (eval (cert8B : ℤ)) (divX_mul_X_add P).symm
    rw [eval_add,eval_mul,eval_X,eval_C] at e
    obtain ⟨hm,hp'⟩ := cert8_shift _ _ hp
    obtain ⟨_,hy,hdiv⟩ := cert8_digit h e (hb 0) hm
    rw [hdiv] at hp'
    rw [← coeff_divX]
    exact ih hy hp' (fun j => by rw [coeff_divX]; exact hb _)

end Selection
