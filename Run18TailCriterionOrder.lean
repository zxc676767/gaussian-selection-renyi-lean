import Run18TailMomentEquivalence

/-! Strict separation of the limiting scales. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {m z : ℝ} {ι : Type*} {F : Filter ι}
variable {b f : ι → ℝ} {N : ι → ℕ}

theorem tailcriterion18_order (hp : 0 < m) :
    StrictMonoOn (tailmoment18Mass m) (Iic 1) := by
  intro x hx y hy hxy
  have h1 := tailmoment18_positive (mem_Iic.mp hx)
  have h2 := tailmoment18_positive (mem_Iic.mp hy)
  have hd : tailmoment18D y < tailmoment18D x :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right hxy (exp_pos _)) _
  exact (div_lt_div_iff₀ h1 h2).mpr (mul_lt_mul_of_pos_left hd (mul_pos hp centerlaw18_pos))

theorem tailcriterion18_zero (m : ℝ) : tailmoment18Mass m 0 = m*centerlaw18L := by
  rw [tailmoment18Mass,tailmoment18D,zero_mul,sub_zero,div_one]

theorem tailcriterion18_strict (hp : 0 < m) (hz : 0 < z) :
    m*centerlaw18L < tailmoment18Mass m (exp (-z)) ∧ tailmoment18Mass m (exp (-z)) < m := by
  have hl := exp_lt_one_iff.mpr (neg_neg_of_pos hz)
  have ho := tailcriterion18_order hp
  have h₁ := ho (mem_Iic.mpr zero_le_one) (mem_Iic.mpr hl.le) (exp_pos (-z))
  have h₂ := ho (mem_Iic.mpr hl.le) (mem_Iic.mpr le_rfl) hl
  rw [tailcriterion18_zero] at h₁
  rw [tailmoment18_one] at h₂
  exact ⟨h₁,h₂⟩

end Selection
