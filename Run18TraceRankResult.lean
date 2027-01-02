import Run18TraceRankIndex
import Run18TraceRankBracket
import Run18TailBranchPair

/-! Whenever all adjacent comparisons follow the ordered cuts, the two extremal follower counts are exactly one plus the two prefix counts. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trrank18_result {H : Fin (n-1) → ℝ} (hs : trrank18Sides n H a h)
    (hm : StrictMono H) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2)) {z : ℕ × ℕ}
    (hv : tailzone18Valid n a h z) : trrank18Rows H h = z := by
  rcases z with ⟨d,l⟩
  unfold tailzone18Valid at hv
  dsimp only at hv
  obtain ⟨hd,hl,hz⟩ := hv
  rcases hz with ⟨rfl,hc⟩|⟨rfl,ht⟩
  · exact trrank18_between hd hl (trrank18_bracket hs hm hd hl ha hh hc)
  let i : Fin (n-1) := ⟨d-1,by omega⟩
  have hi : i.val+1 = d := by dsimp [i]; omega
  have he : h = H i := by
    apply (hs i).2.2.mp
    rw [hi]
    exact (tailbr18_tie hd (by omega) (Nat.succ_pos _) hl ha hh ht.1).mp ht
  rw [he,trrank18_tie hm,hi]

end Selection
