import Run18RateWindowResult
import Run18OrderMoveBase

/-! Below log two, the set of optimal support sizes determines exactly the possible follower multiplicities. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinylift18_pattern (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2))
    (ho : Orbit11Opt false (1+u) h p) (hc : (positiveSupport p).card = 1+l) :
    TwoPattern p 1 l := by
  obtain ⟨k,_,_,ht⟩ := ordmove18_pattern hu hh ho
  have hk : k = l := Nat.add_left_cancel (ht.support_card.symm.trans hc)
  exact hk ▸ ht

theorem tinylift18_win (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2))
    (ht : 1+l ∈ trsupp18Sizes n u h) : tailbr18Win n l (1+u) h := by
  obtain ⟨p,hp,hc⟩ := ht
  exact ⟨p,hp,tinylift18_pattern hu hh hp hc⟩

end Selection
