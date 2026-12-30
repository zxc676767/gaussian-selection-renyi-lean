import Tri8Values
import Rank8Grid

/-! Testing an actual three-label assertion on one
two-dimensional scalar problem and its two one-dimensional edges.
The constraints are explicit and no price calibration is imposed. -/
noncomputable section
open Real SharpGap Set
namespace Selection

def Tri8Box (α : ℝ) : Prop :=
  (∀ d e : ℝ, 0 < d → 0 < e → d < 2.8 → e < 2.91 → d+e < 16/5 →
    α-triadOrder < 2*(d+e) → 0 < tri8Body α d e) ∧
  (∀ e : ℝ, 0 < e → e < 2.91 → α-triadOrder < 2*e → 0 < tri8AtTop α e) ∧
  (∀ d : ℝ, 0 < d → d < 2.8 → α-triadOrder < 2*d → 0 < tri8AtBottom α d)

def tri8Prices (d e : ℝ) (i : Fin 3) := if i = 0 then d else if i = 1 then 0 else -e

theorem tri8_labels (d e : ℝ) :
    tri8Prices d e 0 - tri8Prices d e 1 = d ∧
    tri8Prices d e 1 - tri8Prices d e 2 = e := by
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  have h10 : (1:Fin 3) ≠ 0 := by decide
  simp [tri8Prices,h20,h21,h10]

theorem tri8_card : (positiveSupport triadLaw).card = 3 := by
  have hu : positiveSupport triadLaw = Finset.univ := by
    ext j
    rw [mem_positiveSupport]
    norm_num [triadLaw]
  simp [hu]

theorem tri8_pos (i : Fin 3) : 0 < triadLaw i := by norm_num [triadLaw]

variable {α d e : ℝ}

theorem tri8_test_normal (hr : RankThree α) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hD : 0 < d+e) (hU : d+e < 16/5) :
    let v := tri8Prices d e
    let Y := scorePower triadLaw v α
    0 < divided Y (v 0) (v 1) - divided Y (v 1) (v 2) := by
  have h := tri8_labels d e
  dsimp only
  exact hr triadLaw_prob tri8_card (tri8_pos 0) (tri8_pos 1) (tri8_pos 2)
    (by decide) (by decide) (by decide) (by linarith only [he,h.2])
    (by linarith only [hd,h.1]) (by linarith only [hD,h.1,h.2])
    (by linarith only [hU,h.1,h.2])

theorem RankThree.tri8_box (hr : RankThree α) : Tri8Box α := by
  refine ⟨?_,?_,?_⟩
  · intro d e hd he _ _ hU _
    exact (tri8_body_equiv tri8_card (tri8_pos 0) (tri8_pos 1) (tri8_pos 2)
      (by decide) (by decide) (by decide) (tri8_labels d e).1 (tri8_labels d e).2 hd he α).mp
      (tri8_test_normal hr hd.le he.le (add_pos hd he) hU)
  · intro e he hu _
    have h := tri8_labels 0 e
    exact (tri8_top_equiv triadLaw_prob tri8_card (tri8_pos 0) (tri8_pos 1) (tri8_pos 2)
      (by decide) (by decide) (by decide) (sub_eq_zero.mp h.1) h.2 he α).mp
      (tri8_test_normal hr le_rfl he.le (by linarith only [he]) (by linarith only [hu]))
  intro d hd hu _
  have h := tri8_labels d 0
  exact (tri8_bottom_equiv triadLaw_prob tri8_card (tri8_pos 0) (tri8_pos 1) (tri8_pos 2)
    (by decide) (by decide) (by decide) h.1 (sub_eq_zero.mp h.2) hd α).mp
    (tri8_test_normal hr hd.le le_rfl (by linarith only [hd]) (by linarith only [hu]))


end Selection

