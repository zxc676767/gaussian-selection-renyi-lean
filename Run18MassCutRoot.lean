import Run18MassCostKernel
import TwoLevelProfile

/-! Translate the signed Gaussian probability to the scalar entropy equation. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ} {f w : ℝ → ℝ}

theorem masscut18_bounds (hm : 0 < m) (d : ℝ) :
    masscost18F m d ∈ Ioo (0:ℝ) 1 := by
  rw [masscost18_kernel]
  have ht := twinsecant18_total zero_lt_one m d
  rw [Nat.cast_one,one_mul] at ht
  have hc : 0 < orbit11C 1 0 m (1/2) d := upper17_mass zero_lt_one _ _ _ _ _
  exact ⟨upper17_mass zero_lt_one _ _ _ _ _,
    lt_of_lt_of_eq (lt_add_of_pos_right _ (mul_pos (Nat.cast_pos.mpr hm) hc)) ht⟩

theorem masscut18_power (hm : 0 < m) (α d : ℝ) :
    twoPower 1 m α (masscost18F m d) = orbit11Power 1 0 m α (1/2) d := by
  have ht := twinsecant18_total zero_lt_one m d
  rw [Nat.cast_one,one_mul] at ht
  have h₀ : (0:ℝ) < m := by positivity
  have he : (1 - orbit11A 1 0 m (1/2) d) / m = orbit11C 1 0 m (1/2) d :=
    (div_eq_iff h₀.ne').mpr (by linarith only [ht])
  rw [masscost18_kernel,twoPower,he,orbit11Power]
  simp

theorem masscut18_eq (ha : 1 < α) (hm : 0 < m) (d : ℝ) :
    twoPower 1 m α (masscost18F m d) = exp ((1-α) * twinlevel18H 1 m α d) := by
  rw [masscut18_power hm,twinlevel18_exp zero_lt_one hm ha]

end Selection
