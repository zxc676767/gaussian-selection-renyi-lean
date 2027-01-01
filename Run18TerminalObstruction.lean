import Run18TerminalFinite
import Seed18Positive

/-! An actual obstruction below the three-label order bound. At a
global upper bound on the cuts no forced reversal can occur, but the
terminal comparison is strictly positive in all high dimensions. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {a c : ℝ}

theorem terminal18_no_force (hc : Cut18Bounds c) (ha : 1 < a)
    (hh : c ≤ a) (n : ℕ) [NeZero n] :
    ¬ Jump18Reversal true n a := by
  intro h
  obtain ⟨k,hk,hn,u,v,h₁,h₂,h₃,h₄,_⟩ := (relay18_cross true ha).mp h
  exact (show a < orbit12Cut n k u from h₄).not_le
    ((hc n k hk hn u ⟨h₁,h₂.le.trans h₃⟩).trans hh)

theorem terminal18_obstruction {b : ℝ} (hc : Cut18Bounds c) (hb : 0 < b)
    (ha : c ≤ 1+b) {n : ℕ} (hn : terminal18Cap b ≤ n) :
    ¬ Terminal18Good n b := by
  intro h
  exact terminal18_no_force hc (by linarith only [hb]) ha _
    (h.2.mpr (terminal18_tail hb le_rfl hn))

theorem terminal18_witness :
    ∃ b ∈ Ioo (0:ℝ) (triadOrder-1), Cut18Bounds (1+b) ∧
      ∀ a ≥ b, ∀ n ≥ terminal18Cap b, ¬ Terminal18Good n a := by
  obtain ⟨c,hc,_,_,_,_,_,h,_⟩ := seed18_cutoff
  refine ⟨c-1,⟨sub_pos.mpr hc.1,by linarith only [hc.2]⟩,?_,?_⟩
  · rwa [show 1+(c-1) = c by ring]
  intro a ha n hn he
  have hp := sub_pos.mpr hc.1
  exact terminal18_no_force h (by linarith only [ha,hc.1] : 1 < 1+a)
    (by linarith only [ha]) _ (he.2.mpr (terminal18_tail hp ha hn))

end Selection
