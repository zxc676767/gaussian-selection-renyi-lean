import Cert8Local
import GridSeries

/-! Integer evaluation of the sole starting value needed by the
differential comparison on the full mesh. -/
noncomputable section
namespace Selection

def cert8Start : ℕ :=
  2304331541413851272840340470621701430137808636960057656007354573677282747471969163288304135765548661452189883301412671808536918

def cert8Numer (k a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*(n+1)+k)*cert8Numer k a n + a^(2*(n+1))

theorem cert8_numer (k a n : ℕ) :
    gridSum k n (-(a:ℝ)) * (gridFact k n:ℝ) = cert8Numer k a n := by
  induction n with
  | zero => simp [gridSum,gridFact,cert8Numer]
  | succ n ih =>
    have hd : (gridFact k (n+1):ℝ) = (2*((n:ℝ)+1)+k)*(gridFact k n:ℝ) :=
      by rw [gridFact];push_cast;rfl
    have hv := (Nat.cast_pos.mpr (gridFact_pos k (n+1)) : 0 < (gridFact k (n+1):ℝ))
    rw [gridSum,add_mul,div_mul_cancel₀ _ hv.ne',cert8Numer,hd]
    push_cast
    rw [← ih,pow_mul,pow_mul,neg_sq]
    ring

def cert8Top (n : ℕ) : ℕ := 36*cert8Numer 1 36 n*cert8Numer 0 23 n
def cert8Sub (n : ℕ) : ℕ := 23*cert8Numer 0 36 n*cert8Numer 1 23 n
def cert8Bottom (n : ℕ) : ℕ := cert8Numer 0 36 n*gridFact 1 n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
theorem cert8_start_test :
    cert8Sub 2400 < cert8Top 2400 ∧
    cert8Start*(cert8Top 2400-cert8Sub 2400) ≤ cert8Scale*cert8Bottom 2400 ∧
    cert8Scale*cert8Bottom 2400 ≤ (cert8Start+1)*(cert8Top 2400-cert8Sub 2400) := by
  decide +kernel

end Selection
