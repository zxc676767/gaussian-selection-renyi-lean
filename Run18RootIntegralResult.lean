import Run18RootIntegralSum
import Run18RootDepthBound

/-! An integral of reciprocal component lengths, minus one, counts distinct interior zeros of a continuous function with finite zero set. The formula uses no derivatives. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory

variable {F : ℝ → ℝ} {a b c x y : ℝ}

def rootintegral18Real (F : ℝ → ℝ) (a b : ℝ) :=
  (∫ t in a..b, rootmass18Density F a b t) - 1

def rootintegral18Count (F : ℝ → ℝ) (a b : ℝ) :=
  ⌊rootintegral18Real F a b⌋₊

theorem rootintegral18_result (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a < b) (hf : (rootdepth18Set F a b).Finite) :
    IntervalIntegrable (rootmass18Density F a b) volume a b ∧
    rootintegral18Real F a b = ((rootdepth18Set F a b).ncard : ℝ) ∧
    rootintegral18Count F a b = (rootdepth18Set F a b).ncard := by
  obtain ⟨hi,he⟩ := rootintegral18_sum hc ha hb hab hf.toFinset
    (fun _ => hf.mem_toFinset)
  have hz : rootintegral18Real F a b = ((rootdepth18Set F a b).ncard : ℝ) := by
    rw [rootintegral18Real,he,add_sub_cancel_right,Set.ncard_eq_toFinset_card _ hf]
  exact ⟨hi,hz,by rw [rootintegral18Count,hz,Nat.floor_natCast]⟩

end Selection
