import Run18PhaseCellResult
import Run18RootIntegralPeel

/-! Sum the weighted phase integral over consecutive zero-free cells with every interior zero counted once. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

theorem phasesum18_sum (hab : a < b) (hf : AnalyticOnNhd ℝ F (Icc a b))
    (hg : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 g t)
    (S : Finset ℝ) (hs : ∀ t, t ∈ S ↔ t ∈ Ioo a b ∧ F t = 0) :
    rootmass18On (phasecell18Weight F g) a b
      ((∑ t ∈ S, g t) + g a * phasearc18Start F a - g b * phasearc18End F b) := by
  induction S using Finset.induction_on_min generalizing a with
  | h0 =>
    rw [Finset.sum_empty,zero_add]
    exact phasecell18_result hab hf (fun t ht he =>
      (show t ∉ (∅ : Finset ℝ) by simp) ((hs t).mpr ⟨ht,he⟩)) hg
  | step c S hmin ih =>
    obtain ⟨hz,he,hl,hr⟩ := rootintegral18_peel hmin hs
    have hne : c ∉ S := fun h => lt_irrefl _ (hmin c h)
    have sl : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hz.2.le
    have sr : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hz.1.le
    have left := phasecell18_result hz.1 (F := F) (g := g)
      (fun t ht => hf t (sl ht)) hl (fun t ht => hg t (sl ht))
    have right := ih hz.2 (fun t ht => hf t (sr ht)) (fun t ht => hg t (sr ht)) hr
    rw [Finset.sum_insert hne]
    convert rootmass18_add left right using 1
    simp only [phasearc18Start,phasearc18End,he,if_true]
    ring

end Selection
