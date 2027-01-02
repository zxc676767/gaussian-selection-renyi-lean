import Run18TwinRayResult
import Upper17Law
import VariationFace

/-! Price pairing and total mass for binary block laws. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ}

namespace Orbit11Block
variable (B : Orbit11Block n k 0 m)

theorem twinsecant18_pair (x y : ℝ) :
    ∑ i, B.ray (1/2) y i * B.offsets (1/2) x i =
      -(m * orbit11C k 0 m (1/2) y) * x := by
  let v := -(orbit11C k 0 m (1/2) y * x)
  let w := -(orbit11B k 0 m (1/2) y * (1/2*x))
  have he : ∑ i, B.ray (1/2) y i * B.offsets (1/2) x i = ∑ i, id (B.vector 0 w v i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [ray,offsets,vector,id_eq,w,v]
    split_ifs <;> ring
  rw [he,B.sum 0 w v id rfl]
  simp only [id_eq,v,Nat.cast_zero]
  ring

theorem twinsecant18_width [NeZero n] (hk : 0 < k) (d : ℝ) :
    gaussianWidth (B.ray (1/2) d) = twinray18W k m d := by
  rw [B.upper17_sum hk]
  simp [twinray18W,orbit11Weight,upper17Moment]

end Orbit11Block

theorem twinsecant18_total (hk : 0 < k) (m : ℕ) (d : ℝ) :
    k * orbit11A k 0 m (1/2) d + m * orbit11C k 0 m (1/2) d = 1 := by
  letI : NeZero (k+0+m) := ⟨by omega⟩
  let B : Orbit11Block (k+0+m) k 0 m := Orbit11Block.canon (le_refl _)
  simpa only [Nat.cast_zero,zero_mul,add_zero] using B.upper17_total hk (1/2) d

end Selection
