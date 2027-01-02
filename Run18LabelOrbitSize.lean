import Run18LabelOrbitLevels
import Run18LabelOrbitUnion
import Run18LabelBlockResult

/-! Inside an admitted row, the number of labelled optimizers factors as the number of winning angles times the number of block assignments. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ} [NeZero n]

theorem labelorbit18_one (ha : 1 < α) (hs : Orbit11Strip upper n k l m h)
    (hu : u ∈ rootmoment18Angles α hs) :
    (labelblock18Orbit (orbit11Point α h u hs.1)).card = labelblock18Ways n k l m := by
  obtain ⟨x,y,z,hz,hy,hx,he⟩ := labelorbit18_levels ha hs hu
  rw [he,labelblock18_result _ hz hy hx]

theorem labelorbit18_size (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hs : Orbit11Strip upper n k l m h) :
    (labelorbit18Row upper n k l m α h).card =
      (rootmoment18Angles α hs).card * labelblock18Ways n k l m := by
  classical
  rw [labelorbit18_union ha hh hs,Finset.card_biUnion
    (fun _ hu _ hv hne => labelorbit18_separate ha hs hu hv hne)]
  calc
    _ = ∑ _u ∈ rootmoment18Angles α hs, labelblock18Ways n k l m :=
      Finset.sum_congr rfl fun _ hu => labelorbit18_one ha hs hu
    _ = _ := by rw [Finset.sum_const,smul_eq_mul]

end Selection
