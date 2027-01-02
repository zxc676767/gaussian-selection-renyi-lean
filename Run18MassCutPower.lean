import Run18MassCostKernel
import TwoLevelProfile

/-! The power sum on the distinguished coordinate strictly decreases on the left and strictly increases on the right. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ} {f w : ℝ → ℝ}

def masscut18U (m : ℕ) : ℝ := 1/(1+(m:ℝ))

theorem masscut18_swap (m : ℕ) (α a : ℝ) :
    twoPower 1 m α a = twoPower m 1 α (1-a) := by
  rw [twoPower,twoPower,sub_sub_cancel,add_comm (_ * _ ^ α)]

theorem masscut18_anti (ha : 1 < α) (hm : 0 < m) :
    StrictAntiOn (twoPower 1 m α) (Icc 0 (masscut18U m)) := by
  have he : (m:ℝ)/(m+↑(1:ℕ)) = 1 - masscut18U m := by
    rw [masscut18U,Nat.cast_one,add_comm (m:ℝ)]
    field_simp
  have hi (x : ℝ) (hx : x ∈ Icc 0 (masscut18U m)) :
      1-x ∈ Icc ((m:ℝ)/(m+↑(1:ℕ))) 1 := by
    rw [he]
    exact ⟨sub_le_sub_left hx.2 _,sub_le_self _ hx.1⟩
  intro x hx y hy hxy
  rw [masscut18_swap m α y,masscut18_swap m α x]
  exact twoPower_strict hm zero_lt_one ha (hi y hy) (hi x hx) (sub_lt_sub_left hxy _)

theorem masscut18_mono (ha : 1 < α) (hm : 0 < m) :
    StrictMonoOn (twoPower 1 m α) (Icc (masscut18U m) 1) := by
  simpa only [masscut18U,Nat.cast_one] using twoPower_strict zero_lt_one hm ha

theorem masscut18_expand (hm : 0 < m) (ha : a ≤ 1) (b : ℝ) :
    twoPower 1 m (1+b) a = a^(1+b) + (m:ℝ)^(-b) * (1-a)^(1+b) := by
  have h₀ : (0:ℝ) < m := by positivity
  rw [twoPower,Nat.cast_one,div_one,one_mul,
    Real.div_rpow (sub_nonneg.mpr ha) h₀.le,Real.rpow_neg h₀.le,
    Real.rpow_add h₀ 1 b,Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos h₀ b).ne']
  ring

end Selection
