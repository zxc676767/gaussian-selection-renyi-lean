import Run18TraceRankResult
import Run18TailZoneCount

/-! Read off the exact set of minimizing laws and the number of labelled minimizers directly from the two cut counts. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trstair18Profile (n : ℕ) (u h : ℝ) (H : Fin (n-1) → ℝ) : Prop :=
  let z := trrank18Rows H h
  tailzone18Valid n (1+u) h z ∧
    {p : Fin (n+1) → ℝ | Orbit11Opt false (1+u) h p} =
      tailtie18Orbit n z.1 (1+u) h ∪ tailtie18Orbit n z.2 (1+u) h ∧
    {p : Fin (n+1) → ℝ | Orbit11Opt false (1+u) h p}.ncard = tailzone18Total n z

theorem trstair18_profile {H : Fin (n-1) → ℝ} (hs : trrank18Sides n H (1+u) h)
    (hm : StrictMono H) (ha : 1 < 1+u) (hh : h ∈ Ioo 0 (log 2)) {z : ℕ × ℕ}
    (hv : tailzone18Valid n (1+u) h z) : trstair18Profile n u h H := by
  unfold trstair18Profile
  dsimp only
  rw [trrank18_result hs hm ha hh hv]
  exact ⟨hv,tailzone18_set ha hv,tailzone18_count ha hv⟩

end Selection
