import Run18TwinOpenSlots
import Run18TwinTiesBasic

/-! A unique minimizing support persists locally off the support thresholds. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}

variable [NeZero n]

theorem twinopen18_gap (ha : 1 < α) (hh : 0 < h) (he : TwinOpen18Cell n h)
    (hi : i ∈ Orbit11Supports false n α h) (hn : ¬(Orbit11Supports false n α h).Nontrivial)
    (j : ℕ) : ∀ᶠ t in 𝓝 h, j ≠ i → List12Slot n t j → list12Cost α t i < list12Cost α t j := by
  by_cases hji : j = i
  · exact Eventually.of_forall fun _ ht => (ht hji).elim
  by_cases hj : List12Slot n h j
  · have hw := twinties18_win ha hi
    have hlt : list12Cost α h i < list12Cost α h j := by
      refine (hw.2 j hj).lt_of_ne fun eq => ?_
      have hj' : List12Win n α h j :=
        ⟨hj,fun s hs => eq.symm.trans_le (hw.2 s hs)⟩
      exact hn ⟨j,(orbit11_supports_iff ha).mpr ((list12_win_iff ha).mp hj'),i,hi,hji⟩
    have hu := (twinopen18_cont ha hh he hw.1).tendsto.eventually_lt
      (twinopen18_cont ha hh he hj).tendsto hlt
    filter_upwards [hu] with _ ht _ _
    exact ht
  filter_upwards [twinopen18_absent hh hj] with _ ht _ hs
  exact (ht hs).elim

theorem twinopen18_result (ha : 1 < α) (hh : 0 < h) (he : TwinOpen18Cell n h)
    (hi : i ∈ Orbit11Supports false n α h) (hn : ¬(Orbit11Supports false n α h).Nontrivial) :
    ∀ᶠ t in 𝓝 h, Orbit11Supports false n α t = {i} := by
  have hg : ∀ᶠ t in 𝓝 h, ∀ j : Fin (n+1),
      j.val ≠ i → List12Slot n t j.val → list12Cost α t i < list12Cost α t j.val :=
    eventually_all.mpr fun j => twinopen18_gap ha hh he hi hn j.val
  filter_upwards [hg,(twinopen18_feasible hh he (twinties18_win ha hi).1).2.2] with t ht hs
  have hw : List12Win n α t i := by
    refine ⟨hs,fun j hj => ?_⟩
    rcases eq_or_ne j i with rfl|hne
    · exact le_rfl
    exact (ht ⟨j,Nat.lt_succ_of_le hj.2.1⟩ hne hj).le
  ext j
  rw [mem_singleton_iff]
  constructor
  · intro hj
    have hj' := twinties18_win ha hj
    by_contra hne
    exact (not_lt.mpr (hj'.2 i hs)) (ht ⟨j,Nat.lt_succ_of_le hj'.1.2.1⟩ hne hj'.1)
  rintro rfl
  exact (orbit11_supports_iff ha).mpr ((list12_win_iff ha).mp hw)

end Selection
