import Run18OrderLevelBase
import Run18OrderMoveResult
import Run18OrderPathResult
import Run18OrderUpperResult
import Run18TailBranchFeasible

/-! Outside the two fixed levels, move the order of a feasible endpoint law until its own normalized mass reaches the relevant level. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ordlevel18_left [NeZero n] (hb : ordlevel18Base n t)
    (hu : u ∈ Ioc 0 t) (hh : h ∈ Ioo 0 (log 2)) (hm : centerlaw18M u h ≤ tailtie18Mid 0) :
    tailflat18Class n (1+u) h 1 := by
  rcases hm.eq_or_lt with he|hl
  · exact (hb u hu).2.1 h he
  obtain ⟨hp,he,H,_⟩ := tailbr18_feasible Nat.one_pos (NeZero.pos n)
    (lt_add_of_pos_right _ hu.1) hh
  obtain ⟨v,hv,hv'⟩ := ordpath18_result hu.1 (ordlevel18_pos 0)
    (fun w hw => (hb w ⟨hw.1,hw.2.trans hu.2⟩).1) hp he hh.1 hl
  have hc := (hb v ⟨hv.1,hv.2.le.trans hu.2⟩).2.1 _ hv'
  exact ordmove18_binary hu.1 hv.1 hv.2 hh hp he H hc

theorem ordlevel18_right [NeZero n] (hb : ordlevel18Base n t)
    (hu : u ∈ Ioc 0 t) (hh : h ∈ Ioo 0 (log 2))
    (hx : h < ordupper18H t (tailtie18Mid (n-1)))
    (hm : tailtie18Mid (n-1) ≤ centerlaw18M u h) :
    tailflat18Class n (1+u) h n := by
  rcases hm.eq_or_lt with he|hl
  · exact (hb u hu).2.2 h he.symm
  obtain ⟨hp,he,H,_⟩ := tailbr18_feasible (NeZero.pos n) le_rfl
    (lt_add_of_pos_right _ hu.1) hh
  obtain ⟨v,hv,hv'⟩ := ordupper18_result hu.1 hu.2
    (fun w hw => (hb w hw).1) hp he hx hl
  have hc := (hb v ⟨hu.1.trans hv.1,hv.2.le⟩).2.2 _ hv'
  exact ordmove18_full hu.1 hv.1 hh hp he H hc

end Selection
