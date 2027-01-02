import Run18RateUniversalResult

/-! At fixed positive entropy simultaneous optimality of two given support sizes is inherited by every intermediate dimension where both fit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {d k : ℕ}

theorem raterange18_between (hu : 0 < u) (hd : k+2 ≤ d) (hn : d ≤ n)
    (ht : rateuniversal18Tie n k u h) : rateuniversal18Tie d k u h :=
  ⟨ht.1,(ratetransfer18_down hu hn (by omega) ht.2.1).1,
    (ratetransfer18_down hu hn (by omega) ht.2.2).1⟩

theorem raterange18_jump (hu : 0 < u) (hn : d ≤ n)
    (ht : rateuniversal18Tie d k u h) (he : ¬ rateuniversal18Tie n k u h) :
    ∀ l ∈ trsupp18Sizes n u h, d+1 < l := by
  intro l hl
  apply lt_of_not_ge
  intro hle
  have ha := (ratetransfer18_down hu hn hle hl).2
  exact he ⟨ht.1,ratetransfer18_up hu hn ha ht.2.1,ratetransfer18_up hu hn ha ht.2.2⟩

end Selection
