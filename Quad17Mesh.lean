import Quad17Transfer

noncomputable section
open Set MeasureTheory
namespace Selection

def quad17Step (k : ℕ) : ℝ := (k:ℝ)-14
def quad17Point (k : ℕ) (u : ℝ) : ℝ := quad17Step k + 1/2 + u

def quad17Grid (x w : ℕ → ℝ) (a b : ℝ) :=
  ∑ k ∈ Finset.range 28, quad17Sum x w (fun u => quad17G a b (quad17Point k u))

theorem quad17_mesh {x w : ℕ → ℝ} (hq : Quad17Rule x w) (a b : ℝ) :
    |(∫ t in (-(14:ℝ))..(14:ℝ), quad17G a b t) - quad17Grid x w a b| ≤
      28 * (1/10^32) := by
  have he := intervalIntegral.sum_integral_adjacent_intervals
    (a := quad17Step) (n := 28) (μ := volume)
    (fun _ _ => (quad17_cont a b).intervalIntegrable _ _)
  rw [show quad17Step 0 = -14 by norm_num [quad17Step],
    show quad17Step 28 = 14 by norm_num [quad17Step]] at he
  rw [←he,quad17Grid,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 1/10^32) (fun k hk => ?_)).trans_eq (by simp)
  have hk' : (k:ℝ) ≤ 27 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hr : |quad17Step k + 1/2| ≤ 14 := by
    unfold quad17Step
    rw [abs_le]
    constructor <;> linarith only [hk',Nat.cast_nonneg (α := ℝ) k]
  have t := quad17_local hq a b (quad17Step k + 1/2) hr
  rw [add_sub_cancel_right,show quad17Step k + 1/2 + 1/2 = quad17Step (k+1) by
    unfold quad17Step
    push_cast
    ring] at t
  exact t

end Selection
