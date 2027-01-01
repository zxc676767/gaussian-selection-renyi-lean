import Fx17Run

noncomputable section
open Finset
namespace Selection

def fx17Term (y : ℝ) (n : ℕ) := (-y)^n/(n.factorial:ℝ)
def fx17Coef (r : ℕ) (y : ℝ) (n : ℕ) := fx17Term y n / ((r*n+1:ℕ):ℝ)

theorem fx17_term_next (a b n : ℕ) :
    fx17Term (a/(b:ℝ)) (n+1) =
      -(fx17Term (a/(b:ℝ)) n * ((a:ℝ)/((b*(n+1):ℕ):ℝ))) := by
  unfold fx17Term
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem fx17_local {r a b n v : ℕ} (hb : 0 < b) (hu : 0 < fx17Tick r a b n v) :
    |fx17Term (a/(b:ℝ)) n * fx17Raw (fx17Tick r a b n v) -
      fx17Scale * fx17Coef r (a/(b:ℝ)) n -
      fx17Term (a/(b:ℝ)) (n+1) * fx17Raw v| ≤ 3*|fx17Term (a/(b:ℝ)) n| := by
  have h := mul_le_mul_of_nonneg_right (fx17_floor hb hu) (abs_nonneg (fx17Term (a/(b:ℝ)) n))
  rw [←abs_mul] at h
  rw [fx17_term_next,fx17Coef]
  refine le_trans (le_of_eq ?_) h
  congr 1
  ring

/-- Weighting the local errors by the exponential series avoids
a product of 672 worst-case one-step amplification factors. -/
theorem fx17_series {r a b n l : ℕ} (hb : 0 < b) (hu : 0 < fx17Eval r a b n l) :
    |fx17Term (a/(b:ℝ)) n * fx17Raw (fx17Eval r a b n l) -
      fx17Scale * ∑ i ∈ range l, fx17Coef r (a/(b:ℝ)) (n+i)| ≤
      3 * ∑ i ∈ range l, |fx17Term (a/(b:ℝ)) (n+i)| := by
  induction l generalizing n with
  | zero => simp [fx17Eval,fx17Raw]
  | succ l ih =>
    rw [fx17Eval] at hu ⊢
    have hi := abs_le.mp (ih (n := n+1) (fx17_nonzero hu))
    have hh := abs_le.mp (fx17_local hb hu)
    rw [sum_range_succ',sum_range_succ']
    simp only [←Nat.succ_eq_add_one,Nat.add_succ,Nat.succ_add,Nat.add_zero] at hi hh ⊢
    rw [abs_le]
    constructor <;> linarith only [hi,hh]

end Selection
