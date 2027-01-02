import Run18RateEventTable
import Run18RateTieResult

/-! Each entropy where the global minimum changes support has the displacement predicted by the adjacent equality. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem rateevent18_limit (n : ℕ) [NeZero n] (i : Fin (n-1)) :
    Tendsto (fun u => (centerlaw18M u (rateevent18H n u i) - rung18Next (i.val+1)) /
      ratescale18R u) (𝓝[>] 0) (𝓝 (ratedil18K*rung18Next (i.val+1))) := by
  have hi : i.val+1 < n := by omega
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  refine ratetie18_result (K:=trstair18Box n) (f:=fun u => rateevent18H n u i)
    (Nat.succ_pos i.val) (Nat.lt_succ_self _) isCompact_Icc
    (fun _ hm => trstair18_pos hm) hb ?_ ?_
  · filter_upwards [rateevent18_table n] with u hu
    exact trstair18_box hi.le (hu.2.1 i).2.1
  filter_upwards [rateevent18_table n,(tendsto_nhdsWithin_iff.mp hb).2] with u ht hu
  obtain ⟨hh,_,_,he⟩ := ht.2.1 i
  exact (tailbr18_tie (Nat.succ_pos _) hi.le (Nat.succ_pos _) hi
    (lt_add_of_pos_right _ hu) hh he.1).mp he

end Selection
