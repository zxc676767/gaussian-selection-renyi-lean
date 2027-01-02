import Run18TinyTableResult

/-! The last entry of the truncated table has exactly two support sizes, their two labeled orbits and the stated binomial count. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def tinyevent18Exact (n r : ℕ) (u h : ℝ) :=
  trsupp18Sizes n u h = {r+2,r+3} ∧
  {p : Fin (n+1) → ℝ | Orbit11Opt false (1+u) h p} =
    tailtie18Orbit n (r+1) (1+u) h ∪ tailtie18Orbit n (r+2) (1+u) h ∧
  {p : Fin (n+1) → ℝ | Orbit11Opt false (1+u) h p}.ncard = (n+1)*(n+1).choose (r+2)

theorem tinyevent18_tie {r : ℕ} (ht : tinytable18Law n (r+2) u (rateuniversal18H r u)) :
    tinyevent18Exact n r u (rateuniversal18H r u) := by
  have hi : trrank18Rows (ratewindow18H (r+2) u) (rateuniversal18H r u) = (r+1,r+2) :=
    trrank18_tie ht.1 (rateuniversal18Index r)
  obtain ⟨_,_,_,hv,hs,hc⟩ := ht
  rw [hi] at hv hs hc
  refine ⟨?_,hs,?_⟩
  · rw [trsupp18_sizes hv]
    dsimp only
    rw [show 1+(r+1) = r+2 by omega,show 1+(r+2) = r+3 by omega]
  rw [hc,tailzone18Total,if_neg (show (r+2:ℕ) ≠ r+1 by omega)]

end Selection
