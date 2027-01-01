import Cert8HornerReal
import Fx17Nat

/-! A subtraction that would underflow, or a zero state at any
intermediate step, propagates zero to the final output. Only
strictly positive final states will be used in certificates. -/

noncomputable section
namespace Selection

theorem fx17_nonzero {r a b n v : ℕ} (h : 0 < fx17Tick r a b n v) : 0 < v := by
  by_contra! he
  simp [fx17Tick,Nat.eq_zero_of_le_zero he] at h

def fx17Raw (u : ℕ) := (u:ℝ) - fx17Bias

theorem fx17_floor {r a b n v : ℕ} (hb : 0 < b) (hu : 0 < fx17Tick r a b n v) :
    |fx17Raw (fx17Tick r a b n v) - (fx17Scale:ℝ)/((r*n+1:ℕ):ℝ)
      + (a:ℝ)/((b*(n+1):ℕ):ℝ)*fx17Raw v| ≤ 3 := by
  have hv := fx17_nonzero hu
  unfold fx17Tick at hu ⊢
  rw [if_neg hv.ne'] at hu ⊢
  have h₁ := abs_le.mp (cert8_div_nat fx17Scale (Nat.succ_pos (r*n)))
  have h₂ := abs_le.mp (cert8_div_nat (a*fx17Bias) (Nat.mul_pos hb (Nat.succ_pos n)))
  have h₃ := abs_le.mp (cert8_div_nat (a*v) (Nat.mul_pos hb (Nat.succ_pos n)))
  rw [Nat.cast_mul a] at h₂ h₃
  unfold fx17Raw
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_add,
    mul_sub,div_mul_eq_mul_div,div_mul_eq_mul_div,abs_le]
  constructor <;> linarith only [h₁,h₂,h₃]

end Selection
