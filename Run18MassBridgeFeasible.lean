import Run18MassBridgeOrder
import Run18MassListResult

/-! All entries of the mass-integral list are sorted laws with the prescribed entropy, support and cost. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {r j : ℕ} {p q : Fin n → ℝ} {right : Bool}

theorem massbridge18_feasible [NeZero n] (ha : 1 < α) (hv : MassList18Valid n h right m) :
    let p := masslist18P n right m α h
    Law p ∧ entropy α p = h ∧ gaussianWidth p = masslist18C right m α h ∧
      Antitone p ∧ (positiveSupport p).card = m+1 := by
  obtain ⟨⟨k,l,S,he,hp,hc⟩,_⟩ := masslist18_result ha hv
  have hu : (1/2:ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨hl,hh,hw⟩ := S.feasible ha hu
  dsimp only
  rw [hp,hc]
  exact ⟨hl,hh,hw,massbridge18_order ha S,(S.size ha hu).trans he⟩

end Selection
