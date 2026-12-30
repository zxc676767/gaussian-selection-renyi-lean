import Cert8Lift
import Cert8WideRows

/-! Uniform coefficient budget for a complete integer row. -/
noncomputable section
open Polynomial
namespace Selection

theorem cert8_wide_budget {a b : ℤ} (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    {xs : List ℤ} (hw : ∀ x ∈ xs, |x| ≤ 10^42) :
    let p := cert8Lift (cert8Lin 1 1) (cert8Lin a b) xs
    let d := (16:ℤ)^xs.length
    cert8Bound p.1 (10^42*d) ∧ cert8Bound p.2.1 d ∧ cert8Bound p.2.2 (4*d) := by
  have h2 : |(2:ℤ)| ≤ 2 := by norm_num
  have h1b : |(1:ℤ)| ≤ 2 := by norm_num
  induction xs with
  | nil =>
    have h : cert8Bound 1 1 := by
      intro i
      rw [coeff_one]
      split <;> norm_num
    simp only [cert8Lift,List.length_nil,pow_zero,mul_one]
    refine ⟨fun i => by simp,h,?_⟩
    simpa only [mul_one] using h.lin ha hb
  | cons x xs ih =>
    obtain ⟨h1,h2',h3⟩ := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    have hd : (0:ℤ) ≤ 16^xs.length := pow_nonneg (by norm_num) _
    simp only [cert8Lift,List.length_cons,pow_succ]
    refine ⟨(h1.lin h1b h1b).add (h2'.mul (hw x (List.mem_cons_self ..))) ?_,
      fun j => (h3 j).trans ?_,?_⟩
    · linarith only [hd]
    · linarith only [hd]
    rw [mul_assoc,pow_zero,one_mul,mul_assoc (cert8Lin 1 1)]
    exact ((h3.lin ha hb).mul h2).sub ((h2'.lin h1b h1b).lin h1b h1b) (by linarith only [hd])


theorem cert8Bound.raise {P : ℤ[X]} {d : ℤ} (hp : cert8Bound P d) (k : ℕ) :
    cert8Bound (P*(cert8Lin 1 1)^k) (2^k*d) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ,← mul_assoc,pow_succ]
    intro i
    rw [show cert8Lin 1 1 = 1+X by simp [cert8Lin],mul_add,mul_one,coeff_add]
    have hv : |(P*(cert8Lin 1 1)^k*X).coeff i| ≤ 2^k*d := by
      cases i with
      | zero =>
        rw [coeff_mul_X_zero,abs_zero]
        exact (abs_nonneg _).trans (ih 0)
      | succ i => rw [coeff_mul_X];exact ih _
    rw [← show cert8Lin 1 1 = 1+X by simp [cert8Lin]]
    apply (abs_add_le _ _).trans
    apply (add_le_add (ih i) hv).trans_eq
    ring

def cert8Polynomial (m : ℕ) (xs : List ℤ) : ℤ[X] :=
  (cert8Lift (cert8Lin 1 1) (cert8Lin (-1) 1) xs).1 * (cert8Lin 1 1)^(m-111)

set_option exponentiation.threshold 1024 in
theorem cert8_width (m : ℕ)
    {xs : List ℤ} (hn : xs.length = 112) (hw : ∀ x ∈ xs, |x| ≤ 10^42) (j : ℕ) :
    |(cert8Polynomial m xs).coeff j| < 2^(m+639) := by
  apply ((cert8_wide_budget (a := -1) (b := 1) (by norm_num) (by norm_num) hw).1.raise
    (m-111) j).trans_lt
  rw [hn,pow_add]
  have h : (2:ℤ)^(m-111) ≤ 2^m :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by norm_num))
    (mul_lt_mul_of_pos_left (by norm_num) (pow_pos (by norm_num) _))

end Selection
