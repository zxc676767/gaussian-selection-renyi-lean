import Run18RootTableIndex

/-! The finite image equals the complete sorted stationary candidate list for either optimization direction. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ}

open Classical in
def roottable18Laws (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Fin n → ℝ) :=
  (roottable18Index upper n α h).image (Orbit11Index.law α h)

theorem roottable18_result (ha : 1 < α) :
    p ∈ roottable18Laws upper n α h ↔ p ∈ orbit11List upper n α h := by
  classical
  rw [roottable18Laws,Finset.mem_image,Orbit11Index.list_iff ha]
  exact exists_congr fun I => and_congr (roottable18_index ha I) eq_comm

theorem roottable18_laws (ha : 1 < α) (upper : Bool) (n : ℕ) (h : ℝ) :
    (orbit11List upper n α h).Finite :=
  (roottable18Laws upper n α h).finite_toSet.subset fun _ hp =>
    (roottable18_result ha).mpr hp

end Selection
