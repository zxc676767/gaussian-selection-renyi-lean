import Run18MassListRows

/-! Two-block rays have no hidden middle coordinate. The two smaller mass formulas follow from normalization and reflection. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ} {f w : ℝ → ℝ}
variable {r j : ℕ} {p : Fin n → ℝ}

theorem masslist18_ray (hn : k+0+m ≤ n) (d : ℝ) :
    (Orbit11Block.canon hn).ray (1/2) d =
      rankedMass n k m (orbit11A k 0 m (1/2) d) (orbit11C k 0 m (1/2) d) := by
  ext i
  rw [Orbit11Block.ray,Orbit11Block.canon_eval,rankedMass]
  simp only [Nat.add_zero]
  split_ifs <;> rfl

theorem masslist18_rest (hm : 0 < m) (d : ℝ) :
    (1 - masscost18F m d)/m = orbit11C 1 0 m (1/2) d := by
  have ht := twinsecant18_total zero_lt_one m d
  rw [Nat.cast_one,one_mul] at ht
  rw [masscost18_kernel,div_eq_iff (Nat.cast_pos.mpr hm : (0:ℝ) < m).ne']
  linarith only [ht]

theorem masslist18_flat (hm : 0 < m) :
    (1 - masscut18U m)/m = masscut18U m := by
  rw [← masscut18_zero,masslist18_rest hm,masscost18_kernel]
  simp [orbit11C,orbit11A]

end Selection
