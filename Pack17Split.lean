import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Selection

/-- Forward and reverse packing at a common integer base. -/
def pack17Low (q : ℕ) (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack17Low q u n + q^n*u n

def pack17High (q : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => q*pack17High q v n + v n

def pack17Dot (u v : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, u i*v i

variable {q n A B : ℕ} {u v : ℕ → ℕ}

theorem pack17_low (hq : 2 ≤ q) (hu : ∀ i < n, u i ≤ A) :
    q*pack17Low q u n ≤ 2*A*q^n := by
  induction n with
  | zero => simp [pack17Low]
  | succ n ih =>
    have h := ih (fun i hi => hu i (by omega))
    have h1 := Nat.mul_le_mul_right (A*q^n) hq
    have h2 := Nat.mul_le_mul_left (q*q^n) (hu n (by omega))
    rw [pack17Low,pow_succ]
    linarith only [h,h1,h2]

theorem pack17_dot (hu : ∀ i < n, u i ≤ A) (hv : ∀ i < n, v i ≤ B) :
    pack17Dot u v n ≤ n*A*B := by
  unfold pack17Dot
  refine (Finset.sum_le_sum (g := fun _ => A*B) (fun i hi =>
    Nat.mul_le_mul (hu i (Finset.mem_range.mp hi)) (hv i (Finset.mem_range.mp hi)))).trans_eq ?_
  simp [mul_assoc]

/-- Track the low-order part explicitly. Its uniform bound prevents
a carry into the desired digit even for a non-power-of-two length. -/
theorem pack17_split (hq : 2 ≤ q) (hu : ∀ i < n, u i ≤ A) (hv : ∀ i < n, v i ≤ B) :
    ∃ h r : ℕ, q*pack17Low q u n * pack17High q v n =
      (pack17Dot u v n + h*q)*q^n + r ∧ q*r ≤ 2*n*A*B*q^n := by
  induction n with
  | zero => exact ⟨0,0,by simp [pack17Low,pack17High,pack17Dot]⟩
  | succ n ih =>
    have hl (i) (hi : i < n) := hu i (by omega)
    obtain ⟨h,r,he,hr⟩ := ih hl (fun i hi => hv i (by omega))
    refine ⟨h+u n*pack17High q v n,q*r+q*pack17Low q u n*v n,?_,?_⟩
    · rw [pack17Low,pack17High,show pack17Dot u v (n+1) =
          pack17Dot u v n + u n*v n by exact Finset.sum_range_succ _ _,pow_succ]
      linarith only [congrArg (fun x : ℕ => q*x) he]
    have hh := Nat.mul_le_mul (pack17_low hq hl) (hv n (by omega))
    rw [pow_succ]
    linarith only [Nat.mul_le_mul_left q hh,Nat.mul_le_mul_left q hr]

end Selection
