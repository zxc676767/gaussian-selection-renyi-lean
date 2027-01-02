import Run18RootBoxBounds

/-! Uniform bounds for every positive three-group root, including candidates that lose the objective comparison. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootbox18_result (ha : 1 < α) (hl : 0 < l) (R : Orbit11Root k l m α h u) :
    orbit11Radius k l m α h u ≤ 2*rankU (α-1) ∧
    k+l+m ≤ rankN (rankU (α-1)) ∧ k+l ≤ rankN (rankR (α-1)) := by
  have hk := R.shape.left
  have hm := R.shape.right
  letI : NeZero (k+l+m) := ⟨by omega⟩
  let B := Orbit11Block.canon (le_refl (k+l+m))
  let d := orbit11Radius k l m α h u
  let p := B.ray u d
  have hs : PriceSolution α h p (B.offsets u d) := R.priced ha B
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (hk.trans_eq B.cardA.symm)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (hl.trans_eq B.cardB.symm)
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (hm.trans_eq B.cardC.symm)
  have hd : 0 < d := (R.scale ha).1
  obtain ⟨hz,hy,hx⟩ := R.shape.ordered hd
  have hc : 0 < p t := by
    rw [show p = B.ray u d from rfl,Orbit11Block.ray,B.vecC ht]
    exact hz
  have hb : p t < p j := by
    unfold p Orbit11Block.ray
    rw [B.vecC ht,B.vecB hj]
    exact hy
  have ha' : p j < p i := by
    unfold p Orbit11Block.ray
    rw [B.vecB hj,B.vecA hi]
    exact hx
  have hmin (s) (hp : 0 < p s) : p t ≤ p s := by
    have he : s ∈ B.support := by
      rw [← B.ray_support R.shape d,mem_positiveSupport]
      exact hp
    simp only [Orbit11Block.support,Finset.mem_union] at he
    unfold p Orbit11Block.ray
    rw [B.vecC ht]
    rcases he with (he|he)|he
    · rw [B.vecA he]
      exact (hy.trans hx).le
    · rw [B.vecB he]
      exact hy.le
    rw [B.vecC he]
  obtain ⟨hbox,hsize,hupper⟩ := hs.rootbox18_bounds ha hc hb ha' hmin
  have hi' := (hc.trans hb).trans ha'
  have hv := hbox.1 i t hi' hc
  unfold Orbit11Block.offsets at hv
  rw [B.vecA hi,B.vecC ht,zero_sub,neg_neg,abs_of_pos hd] at hv
  unfold p at hsize
  rw [B.ray_support R.shape d,B.size] at hsize
  refine ⟨hv,hsize,?_⟩
  have hab : (B.first ∪ B.second).card = k+l := by
    rw [Finset.card_union_of_disjoint B.ab,B.cardA,B.cardB]
  rw [← hab]
  apply hupper
  intro s he
  unfold p Orbit11Block.ray
  rw [B.vecB hj]
  rcases Finset.mem_union.mp he with ha|hb
  · rw [B.vecA ha]
    exact hx.le
  rw [B.vecB hb]

end Selection
