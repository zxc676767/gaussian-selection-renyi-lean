import Run18LabelOrbitRow
import Run18NewtonRowsTag

/-! The integer cube indexes a pairwise disjoint partition of the entire finite optimizer set. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ} [NeZero n]

def labeltotal18Part (upper : Bool) (n : ℕ) (α h : ℝ) (b : ℕ × ℕ × ℕ) :=
  labelorbit18Row upper n b.1 b.2.1 b.2.2 α h

open Classical in
theorem labeltotal18_partition (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (upper : Bool) :
    rootfull18Laws upper n α h =
      (newtonrows18Keys n).biUnion (labeltotal18Part upper n α h) := by
  classical
  ext p
  rw [rootfull18_result ha hh,Finset.mem_biUnion]
  constructor
  · intro hp
    obtain ⟨k,l,m,hs,u,_,hp',_⟩ := rootclass18_cover ha hh hp
    exact ⟨(k,l,m),newtonrows18_key (n := n) ⟨k,l,m,u,hs.1⟩,
      (labelorbit18_mem ha hh).mpr ⟨hp,hp'⟩⟩
  rintro ⟨⟨k,l,m⟩,_,hp⟩
  exact ((labelorbit18_mem ha hh).mp hp).1

omit [NeZero n] in
theorem labeltotal18_disjoint {b c : ℕ × ℕ × ℕ} (hne : b ≠ c) :
    Disjoint (labeltotal18Part upper n α h b) (labeltotal18Part upper n α h c) := by
  rcases b with ⟨k,l,m⟩
  rcases c with ⟨r,s,t⟩
  exact labelorbit18_disjoint hne

end Selection
