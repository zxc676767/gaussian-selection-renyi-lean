import Cert8Local
import Cert8Lift

/-! Power-basis lists, simultaneous evaluation and coefficient budgets
for the residual polynomial. -/
noncomputable section
open Polynomial
namespace Selection
set_option exponentiation.threshold 2048

def cert8Power : List ℤ → ℤ[X]
  | [] => 0
  | x::xs => C x + X*cert8Power xs

def cert8Prime : List ℤ → ℤ[X]
  | [] => 0
  | _::xs => cert8Power xs + X*cert8Prime xs

theorem cert8_jet (b : ℤ) (xs : List ℤ) :
    cert8Jet b xs = ((cert8Power xs).eval b,(cert8Prime xs).eval b) := by
  induction xs with
  | nil => simp [cert8Jet,cert8Power,cert8Prime]
  | cons x xs ih => simp only [cert8Jet,ih,cert8Power,cert8Prime,eval_add,eval_mul,eval_C,eval_X]

theorem cert8Bound.shift {P : ℤ[X]} {d : ℤ} (hp : cert8Bound P d) :
    cert8Bound (X*P) d := by
  intro i
  cases i with
  | zero => rw [coeff_X_mul_zero,abs_zero];exact (abs_nonneg _).trans (hp 0)
  | succ i => rw [coeff_X_mul];exact hp i

theorem cert8_zero_bound : cert8Bound 0 0 := by intro i;simp

theorem cert8_list_mul {P : ℤ[X]} {d M : ℤ} (hp : cert8Bound P d)
    {xs : List ℤ} (hw : ∀ x ∈ xs, |x| ≤ M) :
    cert8Bound (cert8Power xs*P) (xs.length*(M*d)) := by
  induction xs with
  | nil => simpa [cert8Power] using cert8_zero_bound
  | cons x xs ih =>
    have h := ih fun y hy => hw y (List.mem_cons_of_mem _ hy)
    rw [cert8Power,add_mul,mul_assoc]
    exact (hp.mul (hw x (List.mem_cons_self ..))).add h.shift (by simp;linarith)

theorem cert8_list_bound {M : ℤ} {xs : List ℤ} (hw : ∀ x ∈ xs, |x| ≤ M) :
    cert8Bound (cert8Power xs) (xs.length*M) := by
  have h : cert8Bound 1 1 := by intro i;rw [coeff_one];split <;> norm_num
  simpa using cert8_list_mul h hw

theorem cert8_prime_bound {M : ℤ} (hm : 0 ≤ M) {xs : List ℤ} (hw : ∀ x ∈ xs, |x| ≤ M) :
    cert8Bound (cert8Prime xs) (xs.length^2*M) := by
  induction xs with
  | nil => simpa [cert8Prime] using cert8_zero_bound
  | cons x xs ih =>
    have hw' := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    rw [cert8Prime]
    apply (cert8_list_bound hw').add (ih hw').shift
    rw [List.length_cons,Nat.cast_succ]
    linarith only [hm,mul_nonneg (Nat.cast_nonneg xs.length) hm]

theorem cert8_list_length (p n : ℕ) : (cert8List p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cert8List,ih]

theorem cert8_list_size (p : ℕ) : (cert8Local p).length = 39 := by
  rw [cert8Local,List.length_reverse,cert8_list_length]

theorem cert8_head_bound (p : ℕ) : |cert8Head p| ≤ 10^130 := by
  rw [abs_le]
  norm_num [cert8Head,cert8Rad,cert8Mid]
  omega

theorem cert8_list_abs (p : ℕ) (x : ℤ) (hx : x ∈ cert8Local p) : |x| ≤ 10^130 := by
  rw [cert8Local,List.mem_reverse] at hx
  generalize 39 = n at hx
  induction n with
  | zero => simp [cert8List] at hx
  | succ n ih =>
    rw [cert8List,List.mem_cons] at hx
    rcases hx with rfl|h
    · exact cert8_head_bound _
    exact ih h

theorem cert8_head (p : ℕ) : cert8Local p = cert8Head p :: (cert8Local p).tail := by
  have h (n : ℕ) : ∃ ys, (cert8List p (n+1)).reverse = cert8Head p :: ys := by
    induction n with
    | zero => exact ⟨[],by simp [cert8List]⟩
    | succ n ih =>
      obtain ⟨ys,hy⟩ := ih
      rw [cert8List,List.reverse_cons,hy]
      exact ⟨ys++[_],rfl⟩
  obtain ⟨ys,hy⟩ := h 38
  rw [cert8Local,hy,List.tail_cons]

end Selection
