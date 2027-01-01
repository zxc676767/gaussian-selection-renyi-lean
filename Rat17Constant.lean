import Pi12Bounds
import Min12Error
import Dot17Error

noncomputable section
open Real
namespace Selection

def rat17Const : ℝ :=
  398942280401432677939946059934381868475858631164934657665925/10^60

set_option maxHeartbeats 1200000 in
theorem rat17_constant : |scoreNormalConst-rat17Const| ≤ 1/10^60 := by
  obtain ⟨hl,hu⟩ := pi12_bounds
  have hp : 0 < 2*π := by positivity
  have he : scoreNormalConst^2*(2*π) = 1 := by
    rw [scoreNormalConst,div_pow,one_pow,Real.sq_sqrt hp.le,div_mul_cancel₀ _ hp.ne']
  have h1 : rat17Const^2*(2*π) ≤ 1 := by
    unfold rat17Const
    linarith only [hu]
  have h2 : 1 ≤ (rat17Const+1/10^60)^2*(2*π) := by
    unfold rat17Const
    linarith only [hl]
  have h3 := le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) scoreNormalConst_pos.le
    (le_of_mul_le_mul_right (h1.trans_eq he.symm) hp)
  have h4 := le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (show 0 ≤ rat17Const+1/10^60 by unfold rat17Const; positivity)
    (le_of_mul_le_mul_right (he.trans_le h2) hp)
  rw [abs_le]
  constructor <;> linarith only [h3,h4]

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 12000 in
theorem rat17_small : tri8Err 672 200 ≤ 1/10^60 := by
  have h : (200:ℕ)^672 * 2 * 10^60 ≤ Nat.factorial 672 := by decide +kernel
  have h' : (200:ℝ)^672 * 2 * 10^60 ≤ (Nat.factorial 672:ℝ) := by exact_mod_cast h
  have hf : (0:ℝ) < (Nat.factorial 672:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [tri8Err,div_mul_eq_mul_div,div_le_div_iff₀ hf (by norm_num),one_mul]
  exact h'

theorem rat17_arg {x : ℝ} (hx : |x| ≤ 20) : |-(x^2)/2| ≤ 200 := by
  rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2]

end Selection
