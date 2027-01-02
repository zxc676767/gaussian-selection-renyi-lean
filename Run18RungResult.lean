import Run18RungFirst
import Run18RungTie

/-! Explicit classification including the exact set of tied counts. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d j k r s : ℕ} {x m : ℝ}

theorem rung18_complete (hd : 0 < d) (hm : 0 < m) (r : ℕ) :
    Rung18Win d m r ↔ r = rung18Index d m ∨
      (r = rung18Index d m+1 ∧ r ≤ d ∧ m = rung18Next (rung18Index d m)) := by
  have hf := rung18_first hd hm
  constructor
  · intro h
    rcases (h.first_le hm).eq_or_lt with e|e
    · exact Or.inl e.symm
    obtain ⟨hh,he⟩ := rung18_adjacent hm hf h e
    exact Or.inr ⟨hh,h.1.2,he⟩
  rintro (rfl|⟨rfl,hr,he⟩)
  · exact hf
  exact rung18_next hm hf hr he

theorem rung18_at (hr : 0 < r) (hd : r < d) (j : ℕ) :
    Rung18Win d (rung18Next r) j ↔ j = r ∨ j = r+1 := by
  have hp : 0 < rung18Next r := rung18_positive hr (Nat.succ_pos r)
  have hx : rung18Index d (rung18Next r) = r := by
    refine le_antisymm ((rung18_index_le hp hd).mpr le_rfl) ?_
    by_contra! hl
    have hw := rung18_first (hr.trans hd) hp
    exact (rung18_step hw.1.1 hl).not_le ((rung18_index_le hp (hl.trans hd)).mp le_rfl)
  rw [rung18_complete (hr.trans hd) hp,hx]
  exact or_congr Iff.rfl ⟨fun h => h.1,fun h => ⟨h,h.trans_le hd,rfl⟩⟩

theorem rung18_monotone (hm : 0 < m) (hx : m < x)
    (hr : Rung18Win d m r) (hs : Rung18Win d x s) : r ≤ s := by
  by_contra! hl
  have hh := (rung18_right hm hs.1.1 hl).mp (hr.2 s hs.1)
  have ht := (rung18_left (hm.trans hx) hs.1.1 hl).mp (hs.2 r hr.1)
  exact hx.not_le (ht.trans hh)

end Selection
