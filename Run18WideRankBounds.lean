import Run18WideEventResult
import Orbit12Profile

/-! Every optimal support for a positive entropy contains at least two labels. All feasible entropy endpoints are included in the existence assertion. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widerank18_bounds {k : ℕ} (hu : 0 < u) (hh : 0 < h)
    (hk : k ∈ trsupp18Sizes n u h) :
    2 ≤ k ∧ k ≤ n+1 ∧ h ≤ log (k:ℝ) := by
  obtain ⟨p,ho,rfl⟩ := hk
  have hs := entropy_le_log_support ho.1 (lt_add_of_pos_right _ hu)
  rw [ho.2.1] at hs
  have hc : (positiveSupport p).card ≤ n+1 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (positiveSupport p)
  refine ⟨?_,hc,hs⟩
  have hp := support_pos ho.1
  by_contra! hx
  have hz : (positiveSupport p).card = 1 := by omega
  rw [hz,Nat.cast_one,log_one] at hs
  exact hh.not_le hs

theorem widerank18_exists (hu : 0 < u) (hh : h ∈ Ioc 0 (log ↑(n+1 : ℕ))) :
    ∃ k, k ∈ trsupp18Sizes n u h := by
  obtain ⟨q,hq⟩ := orbit12_achieved (n:=n+1) false (lt_add_of_pos_right _ hu) ⟨hh.1.le,hh.2⟩
  exact ⟨_,q,hq,rfl⟩

end Selection
