import Run18AngleFloorMass
import Run18AngleBoundResult
import Upper17Law

/-! An a priori strictly positive lower angular cutoff for every root in the entire low-entropy region. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

def anglefloor18Cut (α : ℝ) (r : ℕ) :=
  min (α-1) 1 * anglefloor18P α r

theorem anglefloor18_at (ha : 1 < α) (hl : 0 < l) (R : Orbit11Root k l m α h u)
    (hh : h ≤ log ↑(k+l : ℕ)) :
    min (α-1) 1 * ((m:ℝ) * anglefloor18P α (k+l+m)) < u := by
  have hk := R.shape.left
  letI : NeZero (k+l+m) := ⟨by omega⟩
  let B := Orbit11Block.canon (le_refl (k+l+m))
  let d := orbit11Radius k l m α h u
  obtain ⟨hc,hcb,hba⟩ := R.shape.ordered (R.scale ha).1
  rw [Nat.cast_add] at hh
  have he := anglebound18_result ha (Nat.cast_pos.mpr hk) (Nat.cast_nonneg l)
    (Nat.cast_nonneg m) hc hcb hba (B.upper17_total hk u d) (R.scale ha).2 hh
    R.shape.middle (R.triple hl)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (anglefloor18_mass ha hl R) (Nat.cast_nonneg m))
    (le_min (sub_nonneg.mpr ha.le) zero_le_one)) he

theorem anglefloor18_result (ha : 1 < α) (hl : 0 < l) (R : Orbit11Root k l m α h u)
    (hh : h ≤ log ↑(k+l : ℕ)) : anglefloor18Cut α (k+l+m) < u := by
  have hp : 0 < anglefloor18P α (k+l+m) :=
    mul_pos (by norm_num) (pow_pos (gaussianPhi_pos _) _)
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast R.shape.right
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp.le hm)
    (le_min (sub_nonneg.mpr ha.le) zero_le_one)) (anglefloor18_at ha hl R hh)

end Selection
