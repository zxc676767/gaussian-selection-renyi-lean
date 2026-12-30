import GridBase
import GridSeries

/-! Uniform approximation on the interval used by the grid witnesses. -/
noncomputable section
open Real
namespace Selection

def gridApprox (x : ℝ) := gridInit * gridPoly 0 52 x + gridPoly 1 52 x

theorem grid_tail (k : ℕ) (hk : k = 0 ∨ k = 1) {x : ℝ} (hx : |x| ≤ 4) :
    |gridLast k 52 x| ≤ 1 / 10^19 := by
  have hp := gridFact_pos k 52
  have hn : 4^(2*52+k) * 10^19 ≤ gridFact k 52 := by
    rcases hk with rfl | rfl <;> decide
  have hr : (4:ℝ)^(2*52+k)*10^19 ≤ gridFact k 52 := by exact_mod_cast hn
  have h := pow_le_pow_left₀ (abs_nonneg _) hx (2*52+k)
  unfold gridLast
  rw [abs_div,abs_pow,abs_of_pos (show 0 < (gridFact k 52:ℝ) from Nat.cast_pos.mpr hp),
    div_le_div_iff₀ (Nat.cast_pos.mpr hp) (by norm_num),one_mul]
  exact (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 10^19)).trans hr

theorem gridApprox_deriv (x : ℝ) :
    HasDerivAt gridApprox (1 + x*gridApprox x -
      x*(gridInit * gridLast 0 52 x + gridLast 1 52 x)) x := by
  convert ((gridPoly_deriv 0 52 x).const_mul gridInit).add (gridPoly_deriv 1 52 x) using 1
  unfold gridApprox
  norm_num
  ring

theorem gridApprox_error {x : ℝ} (hx : |x| ≤ 4) : |gridInv x - gridApprox x| ≤ 1/10^11 := by
  apply grid_ode_error _ _ hx
  · have hh : ∀ n : ℕ, gridSum 0 n 0 = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [gridSum,zero_pow (by omega : 2*(n+1) ≠ 0),zero_div,add_zero]
        exact ih
    simp only [gridApprox,gridPoly,pow_zero,hh,mul_one,pow_one,zero_mul,add_zero]
  intro t ht
  refine ⟨_,gridApprox_deriv t,?_⟩
  rw [abs_mul]
  have h : |gridInit * gridLast 0 52 t + gridLast 1 52 t| ≤ 3 / 10^19 := by
    apply le_trans (abs_add _ _)
    rw [abs_mul]
    have hm := mul_le_mul (show |gridInit| ≤ 2 by rw [abs_le];constructor <;> norm_num [gridInit])
      (grid_tail 0 (Or.inl rfl) ht) (abs_nonneg _) (by norm_num)
    linarith only [hm,grid_tail 1 (Or.inr rfl) ht]
  exact (mul_le_mul ht h (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Selection
