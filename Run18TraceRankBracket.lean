import Run18TraceRankSides

/-! A unique winning follower count lies strictly between its neighboring cuts, with one-sided tests at either end. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trrank18_bracket {H : Fin (n-1) → ℝ} (hs : trrank18Sides n H a h)
    (hm : StrictMono H) (hl : 0 < l) (hn : l ≤ n) (ha : 1 < a)
    (hh : h ∈ Ioo 0 (log 2)) (ho : tailflat18Class n a h l) (j : Fin (n-1)) :
    (j.val+1 < l → H j < h) ∧ (l ≤ j.val+1 → h < H j) := by
  constructor
  · intro h1
    let i : Fin (n-1) := ⟨l-2,by omega⟩
    have he : i.val+1+1 = l := by dsimp [i]; omega
    have hji : j ≤ i := Fin.le_def.mpr (by dsimp [i]; omega)
    apply lt_of_le_of_lt (hm.monotone hji)
    apply trrank18_right hs i
    rw [he]
    exact tailbr18_strict hl hn (Nat.succ_pos _) (by omega) ha hh ho (by omega)
  intro h2
  let i : Fin (n-1) := ⟨l-1,by omega⟩
  have he : i.val+1 = l := by dsimp [i]; omega
  have hij : i ≤ j := Fin.le_def.mpr (by dsimp [i]; omega)
  apply lt_of_lt_of_le _ (hm.monotone hij)
  apply trrank18_left hs i
  rw [he]
  exact tailbr18_strict hl hn (Nat.succ_pos _) (by omega) ha hh ho (by omega)

end Selection
