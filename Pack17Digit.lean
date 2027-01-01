import Pack17Split
import Mathlib.Algebra.BigOperators.Intervals

namespace Selection

def pack17Digit (q n x y : ℕ) := (q*x*y / q^n) % q

theorem pack17_digit {q n A B : ℕ} {u v : ℕ → ℕ} (hq : 2 ≤ q)
    (hn : 2*n*A*B < q) (hu : ∀ i < n, u i ≤ A) (hv : ∀ i < n, v i ≤ B) :
    pack17Digit q n (pack17Low q u n) (pack17High q v n) = pack17Dot u v n := by
  obtain ⟨h,r,he,hr⟩ := pack17_split hq hu hv
  have hp : 0 < q^n := pow_pos (by omega) n
  have hlt : r < q^n := by
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hr (Nat.mul_lt_mul_of_pos_right hn hp))
  have hd : pack17Dot u v n < q :=
    (pack17_dot hu hv).trans_lt (by rw [mul_assoc 2,mul_assoc 2] at hn; omega)
  rw [pack17Digit,he,add_comm _ r,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt hlt,
    zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hd]

set_option maxHeartbeats 1500000 in
theorem pack17_flatten (u v : ℕ → ℕ → ℕ) (n : ℕ) :
    pack17Dot (fun a => u (a/64) (a%64)) (fun a => v (a/64) (a%64)) (64*n) =
      ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range 64, u k i*v k i := by
  induction n with
  | zero => simp [pack17Dot]
  | succ n ih =>
    unfold pack17Dot at ih ⊢
    rw [Nat.mul_succ,Finset.sum_range_add,ih,Finset.sum_range_succ _ n]
    rw [Nat.add_left_cancel_iff]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hh := Finset.mem_range.mp hi
    dsimp only
    rw [Nat.add_comm (64*n),Nat.add_mul_div_left _ _ (by decide : 0 < 64),
      Nat.div_eq_of_lt hh,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]

end Selection
