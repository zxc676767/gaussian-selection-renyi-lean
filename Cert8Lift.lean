import Cert8Run
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Homogenised Chebyshev arithmetic over the integers. -/
noncomputable section
open Polynomial
namespace Selection

def cert8Lin (a b : ℤ) : ℤ[X] := C a + C b * X

def cert8Lift (K T : ℤ[X]) : List ℤ → ℤ[X] × ℤ[X] × ℤ[X]
  | [] => (0,1,T)
  | x::xs =>
    let r := cert8Lift K T xs
    (K*r.1+C x*r.2.1,r.2.2,C 2*T*r.2.2-K^2*r.2.1)

theorem cert8_eval (K T : ℤ[X]) (t : ℤ) (xs : List ℤ) :
    let p := cert8Lift K T xs
    (p.1.eval t,p.2.1.eval t,p.2.2.eval t) = cert8Step (K.eval t) (T.eval t) xs := by
  induction xs with
  | nil => simp [cert8Lift,cert8Step]
  | cons x xs ih =>
    rw [cert8Step,← ih]
    simp only [cert8Lift,eval_add,eval_mul,eval_C,eval_sub,eval_pow]

def cert8Bound (P : ℤ[X]) (d : ℤ) : Prop := ∀ i, |P.coeff i| ≤ d

theorem cert8Bound.lin {P : ℤ[X]} {a b d : ℤ}
    (hp : cert8Bound P d) (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    cert8Bound (cert8Lin a b*P) (4*d) := by
  have h (x y : ℤ) (hx : |x| ≤ 2) (hy : |y| ≤ d) : |x*y| ≤ 2*d := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (by norm_num)
  intro i
  rw [cert8Lin,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul]
  have hv : |(X*P).coeff i| ≤ d := by
    cases i with
    | zero =>
      rw [coeff_X_mul_zero,abs_zero]
      exact (abs_nonneg _).trans (hp 0)
    | succ i => rw [coeff_X_mul];exact hp _
  exact (abs_add_le _ _).trans ((add_le_add (h _ _ ha (hp i)) (h _ _ hb hv)).trans_eq (by ring))

theorem cert8Bound.mul {P : ℤ[X]} {d z : ℤ} (hp : cert8Bound P d) {b : ℤ}
    (hz : |z| ≤ b) : cert8Bound (C z*P) (b*d) := by
  intro i
  rw [coeff_C_mul,abs_mul]
  exact mul_le_mul hz (hp i) (abs_nonneg _) ((abs_nonneg _).trans hz)

theorem cert8Bound.add {P Q : ℤ[X]} {a b d : ℤ}
    (hp : cert8Bound P a) (hq : cert8Bound Q b) (hd : a+b ≤ d) :
    cert8Bound (P+Q) d := by
  intro i
  rw [coeff_add]
  exact (abs_add_le _ _).trans ((add_le_add (hp i) (hq i)).trans hd)

theorem cert8Bound.sub {P Q : ℤ[X]} {a b d : ℤ}
    (hp : cert8Bound P a) (hq : cert8Bound Q b) (hd : a+b ≤ d) :
    cert8Bound (P-Q) d := by
  intro i
  rw [coeff_sub]
  exact (abs_sub _ _).trans ((add_le_add (hp i) (hq i)).trans hd)

end Selection
