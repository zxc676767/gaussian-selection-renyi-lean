import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial enclosures for the exponential multiplier exp(-10 y). -/
noncomputable section
open Real Finset
namespace Selection

def cert8Taylor (x : ℝ) := ∑ m ∈ range 96, x^m/m.factorial

theorem cert8_taylor {x : ℝ} (hx : |x| ≤ 1) :
    |exp x-cert8Taylor x| ≤ 1/10^145 := by
  apply (Real.exp_bound hx (by decide : 0 < 96)).trans
  have hf : (10:ℝ)^149 ≤ (Nat.factorial 96:ℝ) :=
    by exact_mod_cast (show 10^149 ≤ Nat.factorial 96 by decide +kernel)
  have hp : 0 < (Nat.factorial 96:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hx)).trans
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  push_cast
  linarith only [hf]

theorem cert8_scale {a b E : ℝ} (ha : |a| ≤ 4) (hb : |b| ≤ 4) (he : |a-b| ≤ E)
    (n : ℕ) : |a^n-b^n| ≤ 8^n*E := by
  have hp : 0 ≤ E := (abs_nonneg _).trans he
  induction n with
  | zero => simp [hp]
  | succ n ih =>
    rw [show a^(n+1)-b^(n+1) = a^n*(a-b)+(a^n-b^n)*b by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_pow,pow_succ]
    have h := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (show |a| ≤ 8 by linarith) n)
      he (abs_nonneg _) (by positivity)
    have j := mul_le_mul ih hb (abs_nonneg _) (by positivity)
    linarith only [h,j,show 0 ≤ 8^n*E by positivity]

def cert8Exp (x : ℝ) := (cert8Taylor (x/32))^32

theorem cert8_exp {x : ℝ} (hx : |x| ≤ 32) :
    |exp x-cert8Exp x| ≤ 1/10^110 := by
  have hh : |x/32| ≤ 1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<32)];linarith
  have ht := cert8_taylor hh
  have ha : |exp (x/32)| ≤ 4 := by
    rw [abs_of_pos (exp_pos _)]
    exact (exp_le_exp.mpr (abs_le.mp hh).2).trans (by linarith only [exp_one_lt_d9])
  have hb : |cert8Taylor (x/32)| ≤ 4 := by
    have h1 := (exp_le_exp.mpr (abs_le.mp hh).2).trans exp_one_lt_d9.le
    rw [abs_le] at ht ⊢
    constructor <;> linarith only [h1,ht,exp_pos (x/32)]
  have h := cert8_scale ha hb ht 32
  rw [← exp_nat_mul,show (↑(32:ℕ):ℝ)*(x/32) = x by push_cast;ring] at h
  exact h.trans (by norm_num)

theorem cert8_exp_box {a b x : ℝ} (ha : -32 ≤ a) (hb : b ≤ 32) (hl : a ≤ x) (hr : x ≤ b) :
    cert8Exp a-1/10^110 ≤ exp x ∧ exp x ≤ cert8Exp b+1/10^110 := by
  have h1 := cert8_exp (abs_le.mpr ⟨ha,hl.trans (hr.trans hb)⟩)
  have h2 := cert8_exp (abs_le.mpr ⟨(ha.trans hl).trans hr,hb⟩)
  constructor
  · exact le_trans (by linarith only [(abs_le.mp h1).1]) (exp_le_exp.mpr hl)
  exact (exp_le_exp.mpr hr).trans (by linarith only [(abs_le.mp h2).2])

end Selection
