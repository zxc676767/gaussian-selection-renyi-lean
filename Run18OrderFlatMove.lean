import Run18OrderFlatPropagate
import Run18OrderFlatLevel
import Run18TailBranchFeasible
import Run18OrderPathResult

/-! Move to a smaller order at the prescribed normalized mass, keeping the proposed equal-tail law fixed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem ordflat18_move (hm : 0 < m) (hb : ordflat18Base c m t) (hu : u ∈ Ioc 0 t)
    (hp : 0 < h) (hl : centerlaw18M u h ≤ m) :
    h ∈ Ioo 0 (log 2) ∧
      ∀ q : Fin (c+1+1) → ℝ, Orbit11Opt true (1+u) h q → TwoPattern q 1 (c+1) := by
  obtain ⟨hd,⟨g,hg,he⟩,hf⟩ := hb u hu
  have hh : h ∈ Ioo 0 (log 2) :=
    ⟨hp,((centerlaw18_mono hu.1 hd).le_iff_le.mp (hl.trans_eq he.symm)).trans_lt hg.2⟩
  refine ⟨hh,?_⟩
  rcases hl.eq_or_lt with hx|hx
  · exact hf h hx
  have ha := lt_add_of_pos_right (1:ℝ) hu.1
  obtain ⟨hp',he',ht,_⟩ := tailbr18_feasible (Nat.succ_pos c) le_rfl ha hh
  obtain ⟨v,hv,hw⟩ := ordpath18_result hu.1 hm
    (fun z hz => (hb z ⟨hz.1,hz.2.trans hu.2⟩).1) hp' he' hp hx
  have hv' := hb v ⟨hv.1,hv.2.le.trans hu.2⟩
  have hs := ordflat18_propagate (lt_add_of_pos_right 1 hv.1) (add_lt_add_left hv.2 1)
    hp' ht (hv'.2.2 _ hw)
  rwa [he'] at hs

end Selection
