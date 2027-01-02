import Run18RootClassBack

/-! Every admitted winning angle admits a three-block description. For a flat law two auxiliary levels have empty blocks. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ} [NeZero n]

theorem labelorbit18_levels (ha : 1 < α) (hs : Orbit11Strip upper n k l m h)
    (hu : u ∈ rootmoment18Angles α hs) :
    ∃ x y z : ℝ, 0 < z ∧ z < y ∧ y < x ∧
      orbit11Point α h u hs.1 = (Orbit11Block.canon hs.1).vector x y z := by
  classical
  have hi := rootclass18_index ha hs (Finset.mem_filter.mp hu).1
  have ht : u ∈ Ioo (0:ℝ) 1 := (Orbit11Index.strip _ hi).2
  rcases hs.2.2 with ⟨hm,hl,_⟩|⟨hm,lo,hi,_⟩
  · subst m
    subst l
    let a := (k : ℝ)⁻¹
    have hk := hs.2.1
    have hp : 0 < a := by unfold a; positivity
    refine ⟨a,a/2,a/4,by linarith,by linarith,by linarith,?_⟩
    ext i
    rw [orbit11Point,if_pos rfl,Orbit11Block.canon_eval,orbit11Uniform,rankedMass]
    simp only [Nat.add_zero]
    split_ifs <;> rfl
  have H : Orbit11Shape k l m u := ⟨hs.2.1,hm,ht.1,ht.2⟩
  obtain ⟨hz,hy,hx⟩ := H.ordered (H.scale ha lo hi).1
  rw [orbit11Point,if_neg hm.ne',orbit11_direct_eq H ha lo hi]
  exact ⟨_,_,_,hz,hy,hx,rfl⟩

end Selection
