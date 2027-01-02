import Run18SignRowsBest
import Run18SignRowsSigned
import Run18RootMomentResult

/-! Dropping the fixed integer coordinates identifies winning indices with winning angles bijectively. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open Classical in
theorem signrows18_angles [NeZero n] (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hs : Orbit11Strip upper n k l m h) :
    ((rootfull18Row upper n k l m α h).filter fun I => I ∈ rootfull18Win upper n α h).card =
      (rootmoment18Angles α hs).card := by
  classical
  let e : ℝ → Orbit11Index n := fun u => ⟨k,l,m,u,hs.1⟩
  have he : Function.Injective e := fun _ _ h => congrArg Orbit11Index.u h
  have hr : rootfull18Row upper n k l m α h = (rootdirect18Row k l m α h).image e := by
    rw [rootfull18Row,dif_pos hs]
  rw [hr,Finset.filter_image,Finset.card_image_of_injective _ he]
  apply congrArg Finset.card
  refine Finset.filter_congr fun u hu => ?_
  have hi : e u ∈ rootfull18Index upper n α h :=
    signrows18_sub upper n k l m α h (by rw [hr]; exact Finset.mem_image_of_mem e hu)
  have hI := hi
  rw [rootfull18_index ha,roottable18_index ha] at hI
  change e u ∈ rootfull18Win upper n α h ↔ _
  rw [signrows18_best ha hh _ hi,← ((e u).track ha hI).1]

end Selection
