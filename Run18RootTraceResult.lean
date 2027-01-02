import Run18RootTraceSum
import Run18RootRankResult

/-! A direct trace for any function on finitely many zeros. The proof includes integrability and uses no regularity of the weight function. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory

variable {F g : ℝ → ℝ} {a c x : ℝ}

def roottrace18 (F g : ℝ → ℝ) :=
  (∫ x in (0:ℝ)..1, rootnext18Weight F g 0 x) - g 1

theorem roottrace18_result (hc : ContinuousOn F (Ioo 0 1))
    (hf : (rootdepth18Set F 0 1).Finite) (g : ℝ → ℝ) :
    IntervalIntegrable (rootnext18Weight F g 0) volume 0 1 ∧
    roottrace18 F g = ∑ t ∈ rootrank18List F, g t := by
  obtain ⟨hi,he⟩ := roottrace18_sum hc le_rfl zero_lt_one (rootrank18List F)
    (fun _ => rootrank18_mem hc hf) g
  exact ⟨hi,by rw [roottrace18,he,add_sub_cancel_right]⟩

theorem roottrace18_test (hc : ContinuousOn F (Ioo 0 1))
    (hf : (rootdepth18Set F 0 1).Finite) (P : ℝ → Prop) [DecidablePred P] :
    roottrace18 F (fun t => if P t then 1 else 0) =
      (((rootrank18List F).filter P).card : ℝ) := by
  rw [(roottrace18_result hc hf _).2,← Finset.sum_filter]
  simp

end Selection
