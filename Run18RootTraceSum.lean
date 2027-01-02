import Run18RootNextResult
import Run18RootIntegralPeel

/-! For arbitrary weights on the zeros, the weighted integral includes exactly one additional contribution from the right endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory

variable {F g : ℝ → ℝ} {a c x : ℝ}

theorem roottrace18_sum (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hab : a < 1)
    (S : Finset ℝ) (hs : ∀ t, t ∈ S ↔ t ∈ Ioo a 1 ∧ F t = 0) (g : ℝ → ℝ) :
    rootmass18On (rootnext18Weight F g a) a 1 ((∑ t ∈ S, g t) + g 1) := by
  induction S using Finset.induction_on_min generalizing a with
  | h0 =>
    rw [Finset.sum_empty,zero_add]
    exact rootnext18_final hc ha hab (fun t ht he =>
      (show t ∉ (∅ : Finset ℝ) by simp) ((hs t).mpr ⟨ht,he⟩)) g
  | step c S hmin ih =>
    obtain ⟨hz,he,hl,hr⟩ := rootintegral18_peel hmin hs
    have hne : c ∉ S := fun h => lt_irrefl _ (hmin c h)
    rw [Finset.sum_insert hne,add_assoc]
    exact rootnext18_result hc ha hz he hl (ih (ha.trans hz.1.le) hz.2 hr)

end Selection
