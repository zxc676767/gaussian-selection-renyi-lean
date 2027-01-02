import Run18TwinReadSide
import Run18TwinJumpIndex

/-! Each one-sided size wins alone on an honest open interval at the change, even at a support threshold. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b s t δ : ℝ} {i j r : ℕ} {right : Bool}
variable [NeZero n]

theorem ordersides18_window (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    ∃ δ > 0, δ ≤ h ∧ h+δ ≤ log n ∧
      (∀ s ∈ Ioo (h-δ) h, Orbit11Supports false n α s = {twinjump18J false n α h}) ∧
      (∀ t ∈ Ioo h (h+δ), Orbit11Supports false n α t = {twinjump18J true n α h}) := by
  obtain ⟨d,hd,hl⟩ := twinread18_local ha hh false
  obtain ⟨e,he,hr⟩ := twinread18_local ha hh true
  let δ := min d e
  have h₁ : δ ≤ d := min_le_left _ _
  have h₂ : δ ≤ e := min_le_right _ _
  obtain ⟨hu,hv⟩ := le_min_iff.mp (h₁.trans hd.2)
  refine ⟨δ,lt_min hd.1 he.1,hu,by linarith only [hv],?_,?_⟩
  · rintro s ⟨hs,hs'⟩
    have he' := hl (h-s) ⟨sub_pos.mpr hs',by linarith only [hs,h₁]⟩
    simpa only [twinsides18At,Bool.false_eq_true,if_false,sub_sub_cancel] using
      he'.trans (twinjump18_index ha hh false).2.2
  rintro t ⟨ht,ht'⟩
  have he' := hr (t-h) ⟨sub_pos.mpr ht,by linarith only [ht',h₂]⟩
  simpa only [twinsides18At,if_true,show h + (t-h) = t by ring] using
    he'.trans (twinjump18_index ha hh true).2.2

end Selection
