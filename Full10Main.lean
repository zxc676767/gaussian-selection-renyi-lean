import Full10Levels
import Full10Cutoff

/-! Statements corresponding to the three-level and cutoff theorems.
The cutoff inequality alone implies all three-level conclusions. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def Full10Theorem21 : Prop :=
  ∀ {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ},
    1 < α → Law p → entropy α p = h → Full10Levels α h p

theorem full10_21 (ht : Slide10Test) : Full10Theorem21 := by
  intro n inst p α h ha hp he
  exact full10_levels_all ht ha hp he

theorem full10_209_implies_21 (ht : Full10Theorem209) : Full10Theorem21 :=
  full10_21 (full10_test_iff.mpr ht)

theorem full10_main (ht : Slide10Test) : Full10Theorem21 ∧ Full10Theorem209 :=
  ⟨full10_21 ht,full10_209 ht⟩

theorem full10_main_iff : Slide10Test ↔ Full10Theorem21 ∧ Full10Theorem209 :=
  ⟨full10_main,fun h => full10_test_iff.mpr h.2⟩

end Selection
