import Cert8Bulk
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Bitwise inspection of a whole row, one signed digit per coefficient. -/
namespace Selection

def cert8Geo (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+B*cert8Geo B n

theorem cert8_geo (b n : ℕ) :
    (b+1)^n = 1 + b*cert8Geo (b+1) n := by
  induction n with
  | zero => simp [cert8Geo]
  | succ n ih => rw [pow_succ,ih,cert8Geo];ring

theorem cert8_mask {B : ℕ} (h : 1 < B) (n : ℕ) :
    cert8Mask B (n+1) = B/2 + B*cert8Mask B n := by
  obtain _|b := B
  · omega
  have hb : 0 < b := by omega
  unfold cert8Mask
  rw [cert8_geo,cert8_geo b n]
  simp only [Nat.add_sub_cancel_left,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hb,cert8Geo]
  ring

theorem cert8_mask_hi (w n : ℕ) :
    (cert8Mask (2^(w+1)) (n+1)).testBit w = true := by
  have hd : 0 < 2^w := Nat.pow_pos (by decide)
  have hb : 1 < 2^(w+1) := by rw [pow_succ]; omega
  rw [cert8_mask hb, Nat.testBit_to_div_mod,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2),
    mul_assoc, Nat.add_mul_div_left _ _ hd,Nat.div_self hd, Nat.add_mul_mod_self_left]
  decide

theorem cert8_unpack {w n x : ℕ} (h : cert8Bulk (2^(w+1)) (n+1) x = true) :
    x % 2^(w+1) < 2^w ∧ cert8Bulk (2^(w+1)) n (x / 2^(w+1)) = true := by
  have hd : 0 < 2^w := Nat.pow_pos (by decide)
  have hb : 1 < 2^(w+1) := by rw [pow_succ]; omega
  have hp : 0 < 2^(w+1) := by omega
  simp only [cert8Bulk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h ⊢
  obtain ⟨h1,h2⟩ := h
  refine ⟨?_,?_,?_⟩
  · have hh := congrArg (fun y => Nat.testBit y w) h2
    simp only [Nat.testBit_and,cert8_mask_hi,Bool.and_true,Nat.zero_testBit] at hh
    rw [Nat.testBit_to_div_mod,decide_eq_false_iff_not] at hh
    rw [← Nat.div_eq_zero_iff_lt hd,pow_succ,Nat.mod_mul_right_div_self]
    omega
  · rw [Nat.div_lt_iff_lt_mul hp]
    rwa [pow_succ] at h1
  have he := congrArg (fun y => y / 2^(w+1)) h2
  simp only [Nat.and_div_two_pow,Nat.zero_div] at he
  rw [cert8_mask hb,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt
    (by rw [pow_succ];omega : 2^(w+1)/2 < 2^(w+1)),zero_add] at he
  exact he

end Selection
