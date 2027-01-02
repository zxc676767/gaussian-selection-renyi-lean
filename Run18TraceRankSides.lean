import Run18TailBranchScore

/-! A deterministic condition relating each adjacent pair of widths to a single prescribed entropy cut. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trrank18Sides (n : ℕ) (H : Fin (n-1) → ℝ) (a h : ℝ) :=
  ∀ i : Fin (n-1), let d := i.val+1; (h < H i → tailbr18W d a h < tailbr18W (d+1) a h) ∧
    (H i < h → tailbr18W (d+1) a h < tailbr18W d a h) ∧
    (tailbr18W d a h = tailbr18W (d+1) a h ↔ h = H i)

theorem trrank18_left {H : Fin (n-1) → ℝ} (hs : trrank18Sides n H a h)
    (i : Fin (n-1)) (ht : tailbr18W (i.val+1) a h < tailbr18W (i.val+1+1) a h) :
    h < H i := by
  rcases lt_trichotomy h (H i) with hh|hh|hh
  · exact hh
  · exact (ht.ne ((hs i).2.2.mpr hh)).elim
  exact (ht.not_le ((hs i).2.1 hh).le).elim

theorem trrank18_right {H : Fin (n-1) → ℝ} (hs : trrank18Sides n H a h)
    (i : Fin (n-1)) (ht : tailbr18W (i.val+1+1) a h < tailbr18W (i.val+1) a h) :
    H i < h := by
  rcases lt_trichotomy h (H i) with hh|hh|hh
  · exact (ht.not_le ((hs i).1 hh).le).elim
  · exact (ht.ne ((hs i).2.2.mpr hh).symm).elim
  exact hh

end Selection
