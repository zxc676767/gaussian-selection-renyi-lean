import Run18RootBoxResult

/-! A lower bound on the smallest group probability at every three-level root, before comparing objective values. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

def anglefloor18P (α : ℝ) (r : ℕ) :=
  1/2 * gaussianPhi (-(2 * rankU (α-1))) ^ (r-1)

theorem anglefloor18_mass (ha : 1 < α) (hl : 0 < l) (R : Orbit11Root k l m α h u) :
    anglefloor18P α (k+l+m) ≤ orbit11C k l m u (orbit11Radius k l m α h u) := by
  have hk := R.shape.left
  have hm := R.shape.right
  letI : NeZero (k+l+m) := ⟨by omega⟩
  let B := Orbit11Block.canon (le_refl (k+l+m))
  let d := orbit11Radius k l m α h u
  let p := B.ray u d
  let v := B.offsets u d
  have hs : PriceSolution α h p v := R.priced ha B
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (hm.trans_eq B.cardC.symm)
  have hd : 0 < d := (R.scale ha).1
  have hv : p i = orbit11C k l m u d := by
    unfold p Orbit11Block.ray
    rw [B.vecC hi]
  have hp : 0 < p i := hv.symm ▸ (R.shape.ordered hd).1
  have hu : d ≤ 2 * rankU (α-1) := (rootbox18_result ha hl R).1
  have hgap (j) (hj : 0 < p j) : -(2 * rankU (α-1)) ≤ v i - v j := by
    have he : j ∈ B.support := by
      rw [← B.ray_support R.shape d,mem_positiveSupport]
      exact hj
    simp only [Orbit11Block.support,Finset.mem_union] at he
    unfold v Orbit11Block.offsets
    rw [B.vecC hi]
    rcases he with (he|he)|he
    · rw [B.vecA he]
      linarith
    · rw [B.vecB he]
      linarith [mul_pos R.shape.middle hd]
    rw [B.vecC he]
    linarith
  have hf := (rank_mass_floor hp hgap).trans_eq ((hs.mass i hp).symm.trans hv)
  have hc : (positiveSupport p).card = k+l+m := by
    unfold p
    rw [B.ray_support R.shape d,B.size]
  rw [hc] at hf
  exact hf

end Selection
