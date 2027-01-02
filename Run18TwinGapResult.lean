import Run18TwinGapNext

/-! Every interior point away from a direct change has a unique immediately preceding boundary. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

theorem twingap18_prev (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (he : h ∉ twinjump18E n α) :
    TwinGap18 n α (twingap18U n α h) (twingap18V n α (twingap18U n α h)) ∧
    h ∈ Ioo (twingap18U n α h) (twingap18V n α (twingap18U n α h)) := by
  let S := insert (0:ℝ) (twinjump18E n α) ∩ Iio h
  have hf : S.Finite := ((twinjump18_finite (n:=n) ha).insert 0).subset inter_subset_left
  have ht : (0:ℝ) ∈ S := ⟨Or.inl rfl,hh.1⟩
  have hu : twingap18U n α h ∈ S := Set.Nonempty.csSup_mem ⟨_,ht⟩ hf
  have hlt : twingap18U n α h < h := hu.2
  have H := twingap18_next ha hu.1 (hlt.trans hh.2)
  refine ⟨H,hlt,?_⟩
  rcases H.right with hH|hJ
  · exact hh.2.trans_eq hH.symm
  by_contra! hle
  have hne : twingap18V n α (twingap18U n α h) ≠ h := fun e => he (e ▸ hJ)
  have hv : twingap18V n α (twingap18U n α h) ∈ S := ⟨Or.inr hJ,hle.lt_of_ne hne⟩
  exact (not_le.mpr H.sep) (le_csSup hf.bddAbove hv)

theorem twingap18_result (ha : 1 < α) (H : TwinGap18 n α a b) (hh : h ∈ Ioo a b) :
    twingap18U n α h = a := by
  let S := insert (0:ℝ) (twinjump18E n α) ∩ Iio h
  have hf : S.Finite := ((twinjump18_finite (n:=n) ha).insert 0).subset inter_subset_left
  have ht : a ∈ S := ⟨H.left,hh.1⟩
  apply le_antisymm _ (le_csSup hf.bddAbove ht)
  apply csSup_le (show S.Nonempty from ⟨_,ht⟩)
  rintro t ⟨ht,hu⟩
  rcases ht with rfl|he
  · exact H.lower
  exact le_of_not_gt (fun hlt => (H.inside ⟨hlt,lt_trans hu hh.2⟩).2 he)

end Selection
