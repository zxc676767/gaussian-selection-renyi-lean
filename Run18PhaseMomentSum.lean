import Run18PhaseMomentKernel

/-! Trace on any closed tail inside the analytic domain. The exact boundary correction at the cut includes cuts at zeros. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

variable {W w G : ℝ → ℝ}

theorem phasemoment18_sum (he : EqOn G F (Ioo 0 1))
    (hw : EqOn W w (Ioo 0 1)) (ha : AnalyticOnNhd ℝ W (Ioo 0 1))
    (hg : ContDiff ℝ 1 g) (hx : a ∈ Ico (0:ℝ) 1)
    (hG : AnalyticOnNhd ℝ G (Icc a 1)) (hW : AnalyticOnNhd ℝ W (Icc a 1))
    (hr : G 1 = 0) (S : Finset ℝ) (hs : ∀ t, t ∈ S ↔ t ∈ Ioo a 1 ∧ G t = 0) :
    rootmass18On (phasemoment18Weight F w g) a 1
      ((∑ t ∈ S, g (w t)) + g (W a) * phasearc18Start G a + g (W 1)/2) := by
  have hd : ∀ t ∈ Icc a (1:ℝ), ContDiffAt ℝ 1 (g ∘ W) t :=
    fun t ht => hg.contDiffAt.comp t (hW t ht).contDiffAt
  have hi := phasesum18_sum hx.2 hG hd S hs
  have ht : (∑ t ∈ S, (g ∘ W) t) = ∑ t ∈ S, g (w t) := by
    refine Finset.sum_congr rfl ?_
    intro t h
    have hu := ((hs t).mp h).1
    exact congrArg g (hw (show t ∈ Ioo (0:ℝ) 1 from ⟨hx.1.trans_lt hu.1,hu.2⟩))
  rw [ht,Function.comp_apply,Function.comp_apply,phasearc18End,if_pos hr] at hi
  apply rootmass18_congr (f := phasecell18Weight G (g ∘ W)) hx.2.le
  · exact fun t h => phasemoment18_kernel he hw ha hg ⟨hx.1.trans_lt h.1,h.2⟩
  convert hi using 1
  ring

end Selection
