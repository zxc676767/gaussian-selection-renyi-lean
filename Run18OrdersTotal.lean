import Run18OrdersGaussian
import Run18OrdersStatement

/-! Theorem 17. The selection part quantifies over all admissible
observation models, with no independence assumption on their rows. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


theorem theorem17 :
    Orders18Independent ∧
    ∀ (n : ℕ) [NeZero n] (D a h : ℝ), 0 < D → 1 < a → h ∈ Icc 0 (log n) →
      IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ entropy a p = h})
        (bridge18Scale D * orbit11Answer true n a h) ∧
      bridge18Winners n D a h = {p | Orbit11Opt true a h p} := by
  refine ⟨orders18_independent,?_⟩
  intro n hn D a h hd ha hh
  exact orders18_selection hd ha hh

end Selection
