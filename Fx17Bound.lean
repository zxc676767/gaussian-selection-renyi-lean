import Fx17Series
import Rat17Cast

noncomputable section
open Finset Real
namespace Selection

def fx17Out (u : ℕ) := fx17Raw u / (fx17Scale:ℝ)

theorem fx17_abs (y : ℝ) (hy : 0 ≤ y) (l : ℕ) :
    ∑ i ∈ range l, |fx17Term y i| ≤ exp y := by
  simp only [fx17Term,abs_div,abs_pow,abs_neg,abs_of_nonneg hy,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  exact Real.sum_le_exp_of_nonneg hy l

theorem fx17_exp {y : ℝ} (hu : y ≤ 200) :
    3*exp y/(fx17Scale:ℝ) ≤ 1/10^80 := by
  have he : exp y ≤ 3^200 := by
    have h : y ≤ (200:ℕ)*(1:ℝ) := by norm_num; exact hu
    refine (exp_le_exp.mpr h).trans ?_
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _
  unfold fx17Scale
  push_cast
  linarith only [he]

theorem fx17_bound {r a b l : ℕ} (hb : 0 < b) (hy : (a:ℝ)/b ≤ 200)
    (hu : 0 < fx17Eval r a b 0 l) :
    |fx17Out (fx17Eval r a b 0 l) - ∑ i ∈ range l, fx17Coef r (a/(b:ℝ)) i| ≤ 1/10^80 := by
  have hs := fx17_series hb hu
  rw [show fx17Term (a/(b:ℝ)) 0 = 1 by simp [fx17Term],one_mul] at hs
  simp only [zero_add] at hs
  have h := hs.trans (mul_le_mul_of_nonneg_left (fx17_abs _ (by positivity) _) (by norm_num))
  have hm : (0:ℝ) < fx17Scale := by unfold fx17Scale; positivity
  rw [fx17Out,div_sub' _ _ _ hm.ne',abs_div,abs_of_pos hm]
  exact (div_le_div_of_nonneg_right h hm.le).trans (fx17_exp hy)

end Selection
