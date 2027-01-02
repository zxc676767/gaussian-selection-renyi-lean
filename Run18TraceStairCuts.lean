import Run18TraceRankSides
import Run18TailTieWitness
import Run18TraceCrossSingle
import Run18TraceStairWindow

/-! Each actual tie fixes the comparison everywhere on the same compact set. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trstair18_sides {K : Set ℝ} {H : Fin (n-1) → ℝ}
    (hu : 0 < u) (hw : ∀ i : Fin (n-1), tailtie18Witness n (i.val+1) ε u (H i))
    (hs : ∀ i : Fin (n-1), trcross18Single (i.val+1) (i.val+1+1) u (K ∪ trstair18Box n))
    (hh : centerlaw18M u h ∈ K) : trrank18Sides n H (1+u) h := by
  intro i
  obtain ⟨hv,hx,_,ht⟩ := hw i
  have hi : i.val+1 < n := by omega
  have he := (tailbr18_tie (Nat.succ_pos _) hi.le (Nat.succ_pos _) hi
    (lt_add_of_pos_right _ hu) hv ht.1).mp ht
  exact trcross18_sides (hs i) (Or.inr (trstair18_box hi.le hx)) he (Or.inl hh)

end Selection
