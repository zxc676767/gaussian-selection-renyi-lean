import Run18PhaseLowRate
import Run18AngleFloorResult

/-! Log separation for the leading groups and a positive last-group floor on every bounded segment of a Gaussian entropy arc. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}

theorem phaselow18_scores (S : Orbit11Shape k l m u) (hl : 0 < l) (hd : 0 < d) :
    rankMean 1 * (u*d) ≤ log (orbit11A k l m u d / orbit11B k l m u d) := by
  have hk := S.left
  letI : NeZero (k+l+m) := ⟨by omega⟩
  let B := Orbit11Block.canon (le_refl (k+l+m))
  let p := B.ray u d
  let z := B.offsets u d
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (hk.trans_eq B.cardA.symm)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (hl.trans_eq B.cardB.symm)
  have he : positiveSupport p = B.support := B.ray_support S d
  have hi' : i ∈ B.support := Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have hj' : j ∈ B.support := Finset.mem_union_left _ (Finset.mem_union_right _ hj)
  have hp : 0 < p i := mem_positiveSupport.mp (he.symm ▸ hi')
  have hv : z i - z j = u*d := by
    unfold z Orbit11Block.offsets
    rw [B.vecA hi,B.vecB hj]
    ring
  have hy := phaselow18_rate (z:=z) (B.ray_law hk u d) hp
    (sub_pos.mp (hv.symm ▸ mul_pos S.middle hd : 0 < z i-z j))
  rw [hv,show z = B.offsets u d from rfl,B.ray_score he u d hi',B.ray_score he u d hj'] at hy
  unfold Orbit11Block.ray at hy
  rw [B.vecA hi,B.vecB hj] at hy
  exact hy

theorem phaselow18_floor (S : Orbit11Shape k l m u) (hd : 0 < d) (hy : d ≤ y) :
    1/2 * gaussianPhi (-y) ^ (k+l+m-1) ≤ orbit11C k l m u d := by
  have hk := S.left
  letI : NeZero (k+l+m) := ⟨by omega⟩
  let B := Orbit11Block.canon (le_refl (k+l+m))
  let p := B.ray u d
  let z := B.offsets u d
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (S.right.trans_eq B.cardC.symm)
  have he : positiveSupport p = B.support := B.ray_support S d
  have hi' : i ∈ B.support := Finset.mem_union_right _ hi
  have hp : 0 < p i := mem_positiveSupport.mp (he.symm ▸ hi')
  have hgap (j) (hj : 0 < p j) : -y ≤ z i - z j := by
    have hu := mem_positiveSupport.mpr hj
    rw [he] at hu
    simp only [Orbit11Block.support,Finset.mem_union] at hu
    unfold z Orbit11Block.offsets
    rw [B.vecC hi]
    rcases hu with (hu|hu)|hu
    · rw [B.vecA hu]
      linarith
    · rw [B.vecB hu]
      linarith [mul_pos S.middle hd]
    rw [B.vecC hu]
    linarith
  have hf := rank_mass_floor hp hgap
  rw [he,B.size,show z = B.offsets u d from rfl,B.ray_score he u d hi'] at hf
  unfold Orbit11Block.ray at hf
  rw [B.vecC hi] at hf
  exact hf

end Selection
