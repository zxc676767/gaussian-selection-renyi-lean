import Pack17Split

namespace Selection
set_option exponentiation.threshold 2048

theorem chunk17_low (q : ℕ) (u : ℕ → ℕ) (a b : ℕ) :
    pack17Low q u (a+b) = pack17Low q u a +
      q^a*pack17Low q (fun i => u (a+i)) b := by
  induction b with
  | zero => simp [pack17Low]
  | succ b ih =>
    rw [←Nat.add_assoc,pack17Low,ih,pack17Low,pow_add]
    ring

theorem chunk17_high (q : ℕ) (u : ℕ → ℕ) (a b : ℕ) :
    pack17High q u (a+b) = q^b*pack17High q u a +
      pack17High q (fun i => u (a+i)) b := by
  induction b with
  | zero => simp [pack17High]
  | succ b ih =>
    rw [←Nat.add_assoc,pack17High,ih,pack17High,pow_succ]
    ring

def chunk17Part (q L k : ℕ) := (L/q^(64*k)) % q^64

theorem chunk17_forward (q L : ℕ) (u : ℕ → ℕ) (hL : L < q^1792)
    (h : ∀ k < 28, chunk17Part q L k =
      pack17Low q (fun j => u (64*k+j)) 64) :
    L = pack17Low q u 1792 := by
  have hp : ∀ n ≤ 28, L%q^(64*n) = pack17Low q u (64*n) := by
    intro n hn
    induction n with
    | zero => simp [pack17Low,Nat.mod_one]
    | succ n ih =>
      rw [Nat.mul_succ,pow_add,Nat.mod_mul,chunk17_low,ih (by omega)]
      rw [←h n (by omega)]
      rfl
  have hh : L%q^1792 = pack17Low q u 1792 := hp 28 le_rfl
  rwa [Nat.mod_eq_of_lt hL] at hh

theorem chunk17_backward (q L : ℕ) (u : ℕ → ℕ) (hL : L < q^1792)
    (h : ∀ k < 28, chunk17Part q L (27-k) =
      pack17High q (fun j => u (64*k+j)) 64) :
    L = pack17High q u 1792 := by
  have hp : ∀ n ≤ 28, L/q^(64*(28-n)) = pack17High q u (64*n) := by
    intro n hn
    induction n with
    | zero =>
      change L/q^1792 = 0
      exact Nat.div_eq_of_lt hL
    | succ n ih =>
      rw [Nat.mul_succ,chunk17_high,←ih (by omega),←h n (by omega)]
      rw [show 28-(n+1)=27-n by omega,show 64*(28-n) = 64*(27-n)+64 by omega,
        pow_add,←Nat.div_div_eq_div_mul,chunk17Part,add_comm,Nat.mod_add_div]
  have hh : L/q^0 = pack17High q u 1792 := hp 28 le_rfl
  rwa [pow_zero,Nat.div_one] at hh

end Selection
