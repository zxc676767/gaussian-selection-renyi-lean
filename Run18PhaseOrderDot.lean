import Orbit11Arc
import StrictWidth

/-! The offset cost of any ray on the same support splits into its middle and lower blocks. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M A B C β : ℝ}
variable {F G : ℝ → ℝ} {upper : Bool}
open MeasureTheory

theorem Orbit11Block.phaseorder18_dot (P : Orbit11Block n k l m) (u d v e : ℝ) :
    ∑ i, P.ray u d i * P.offsets v e i =
      -(e * (v * l * orbit11B k l m u d + m * orbit11C k l m u d)) := by
  have he (i : Fin n) :
      P.ray u d i * P.offsets v e i =
      P.vector 0 (orbit11B k l m u d * (-(v*e))) (orbit11C k l m u d * (-e)) i := by
    by_cases hi : i ∈ P.support
    · simp only [Orbit11Block.support,Finset.mem_union] at hi
      unfold Orbit11Block.ray Orbit11Block.offsets
      rcases hi with (hi|hi)|hi
      · rw [P.vecA hi,P.vecA hi,P.vecA hi,mul_zero]
      · rw [P.vecB hi,P.vecB hi,P.vecB hi]
      rw [P.vecC hi,P.vecC hi,P.vecC hi]
    rw [Orbit11Block.ray,P.vecZero hi,P.vecZero hi,zero_mul]
  simp only [he]
  have hp := P.sum 0 (orbit11B k l m u d * (-(v*e))) (orbit11C k l m u d * (-e))
    (fun x => x) rfl
  dsimp only at hp
  rw [hp]
  ring

end Selection
