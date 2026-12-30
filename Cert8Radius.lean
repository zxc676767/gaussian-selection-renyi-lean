import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Choose a radius making the requested binomial term maximal. -/
noncomputable section
open Finset
namespace Selection

theorem cert8_radius {M k : ℕ} (hk : k ≤ M) :
    ∃ r : ℝ, 0 < r ∧ (1+r)^M ≤ ((M:ℝ)+1)*M.choose k*r^k := by
  let r : ℝ := (↑(k+1:ℕ):ℝ)/↑(M-k+1:ℕ)
  have hr : 0 < r := by unfold r;positivity
  let f (j : ℕ) : ℝ := (M.choose j:ℝ)*r^j
  have hf (j : ℕ) : 0 ≤ f j := by unfold f;positivity
  have he (j : ℕ) : f (j+1) * ↑(j+1:ℕ) = f j * (↑(M-j:ℕ)*r) := by
    have h : (M.choose (j+1):ℝ)*↑(j+1:ℕ) = (M.choose j:ℝ)*↑(M-j:ℕ) :=
      by exact_mod_cast Nat.choose_succ_right_eq M j
    unfold f
    rw [pow_succ]
    calc
      _ = ((M.choose (j+1):ℝ)*↑(j+1:ℕ))*r^j*r := by ring
      _ = _ := by rw [h];ring
  have hb (j : ℕ) : f j ≤ f k := by
    rcases le_total j k with h|h
    · induction h using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ j hj ih =>
        apply le_trans _ ih
        apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Nat.succ_pos j) : (0:ℝ) < ↑(j+1:ℕ))
        rw [he]
        apply mul_le_mul_of_nonneg_left _ (hf j)
        unfold r
        rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm _ (↑(k+1:ℕ):ℝ)]
        exact mul_le_mul (by exact_mod_cast (show j+1 ≤ k+1 by omega))
          (by exact_mod_cast (show M-k+1 ≤ M-j by omega)) (by positivity) (by positivity)
    induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      apply le_trans _ ih
      apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Nat.succ_pos j) : (0:ℝ) < ↑(j+1:ℕ))
      rw [he]
      apply mul_le_mul_of_nonneg_left _ (hf j)
      unfold r
      rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ (↑(k+1:ℕ):ℝ)]
      exact mul_le_mul (by exact_mod_cast (show k+1 ≤ j+1 by omega))
        (by exact_mod_cast (show M-j ≤ M-k+1 by omega)) (by positivity) (by positivity)
  refine ⟨r,hr,?_⟩
  rw [add_comm 1,add_pow]
  simp only [one_pow,mul_one]
  calc
    _ = ∑ j ∈ range (M+1), f j := sum_congr rfl fun j _ => mul_comm _ _
    _ ≤ ∑ _j ∈ range (M+1), f k := sum_le_sum fun j _ => hb j
    _ = _ := by simp [f,mul_assoc]

end Selection
