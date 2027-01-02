import Run18TwinTiesBasic
import Run18TwinSlotsResult

/-! At fixed order in any finite dimension, only finitely many positive entropy levels have minimizing laws of different support sizes. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}
variable [NeZero n]

def twinties18Pair (n i j : ℕ) (α : ℝ) :=
  {h : ℝ | 0 < h ∧ i < j ∧ i ∈ Orbit11Supports false n α h ∧ j ∈ Orbit11Supports false n α h}

theorem twinties18_pair (ha : 1 < α) (i j : ℕ) :
    (twinties18Pair n i j α).Finite := by
  by_cases he : (twinties18Pair n i j α).Nonempty
  · obtain ⟨t,ht,hij,hi,_⟩ := he
    have h₁ := (twinties18_bounds ha ht hi).1
    obtain ⟨m,rfl⟩ : ∃ m, i = m+1 := ⟨i-1,by omega⟩
    obtain ⟨r,rfl⟩ : ∃ r, j = r+1 := ⟨j-1,by omega⟩
    apply (twinslots18_result (m:=m) (j:=r) ha (by omega) (by omega)
      (startband18_unit n α).1).subset
    rintro h ⟨hh,_,hu,hv⟩
    exact ⟨⟨twinties18_floor ha hh hij hu hv,(twinties18_bounds ha hh hu).2.2⟩,
      ((twinties18_win ha hu).value ha).trans ((twinties18_win ha hv).value ha).symm⟩
  rw [not_nonempty_iff_eq_empty.mp he]
  exact finite_empty

def twinties18Set (n : ℕ) (α : ℝ) :=
  {h : ℝ | 0 < h ∧ (Orbit11Supports false n α h).Nontrivial}

theorem twinties18_result (ha : 1 < α) : (twinties18Set n α).Finite := by
  have hf : (⋃ i : Fin (n+1), ⋃ j : Fin (n+1), twinties18Pair n i.val j.val α).Finite :=
    Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => twinties18_pair ha _ _
  apply hf.subset
  rintro h ⟨hh,i,hi,j,hj,hne⟩
  have hi' : i < n+1 := Nat.lt_succ_of_le (twinties18_bounds ha hh hi).2.1
  have hj' : j < n+1 := Nat.lt_succ_of_le (twinties18_bounds ha hh hj).2.1
  simp only [Set.mem_iUnion]
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ⟨⟨i,hi'⟩,⟨j,hj'⟩,hh,hlt,hi,hj⟩
  exact ⟨⟨j,hj'⟩,⟨i,hi'⟩,hh,hlt,hj,hi⟩

end Selection
