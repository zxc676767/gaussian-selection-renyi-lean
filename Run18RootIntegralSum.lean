import Run18RootIntegralPeel
import Run18RootMassResult

/-! Inducting from the least remaining zero counts all complementary intervals with unit weight, irrespective of multiplicity. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory

variable {F : ℝ → ℝ} {a b c x y : ℝ}

theorem rootintegral18_sum (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a)
    (hb : b ≤ 1) (hab : a < b) (S : Finset ℝ)
    (hs : ∀ t, t ∈ S ↔ t ∈ Ioo a b ∧ F t = 0) :
    rootmass18On (rootmass18Density F a b) a b ((S.card : ℝ) + 1) := by
  induction S using Finset.induction_on_min generalizing a with
  | h0 =>
    rw [Finset.card_empty,Nat.cast_zero,zero_add]
    exact rootmass18_unit hc ha hb hab fun t ht he =>
      (show t ∉ (∅ : Finset ℝ) by simp) ((hs t).mpr ⟨ht,he⟩)
  | step c S hmin ih =>
    obtain ⟨hz,he,hl,hr⟩ := rootintegral18_peel hmin hs
    have h₁ := rootmass18_unit hc ha (hz.2.le.trans hb) hz.1 hl
    have h₂ := ih (ha.trans hz.1.le) hz.2 hr
    have hne : c ∉ S := fun h => lt_irrefl _ (hmin c h)
    rw [Finset.card_insert_of_not_mem hne,Nat.cast_add,Nat.cast_one,
      show (S.card:ℝ)+1+1 = 1+(S.card+1) by ring]
    exact rootmass18_result hc ha hb hz he h₁ h₂

end Selection
