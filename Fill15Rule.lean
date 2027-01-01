import Class15Stop
import Node12List

noncomputable section
open Real Set
namespace Selection

variable {n r : ℕ} {α h : ℝ}

theorem fill15_three (ha : 1 < α) (ht : List12Third α h) :
    Orbit11Exception 3 α h := by
  have hs : List12Slot 3 h 3 :=
    ⟨by decide,le_rfl,Or.inr ⟨ht.2.2.1,by simpa using ht.2.2.2.2.1⟩⟩
  refine (list12_exception_iff ha).mpr ⟨ht,hs,fun s hsig => ?_⟩
  have he : list12Cost α h 3 = orbit11Answer false 3 α h := by
    rw [list12Cost,if_pos ⟨rfl,ht⟩]
  exact he.trans_le (hsig.bound ha)

theorem fill15_third_iff (ha : 1 < α) :
    List12Third α h ↔ Orbit11Exception 3 α h :=
  ⟨fill15_three ha,fun h3 => ((list12_exception_iff ha).mp h3).1⟩

theorem fill15_cost (hc : List12PureHyp 3 α h) (ha : 1 < α) :
    list12Cost α h = list12Endpoints α h := by
  have hn : ¬ List12Third α h := by
    intro ht
    obtain ⟨p,ho,he⟩ := fill15_three ha ht
    exact he.not_le (hc p ho.1 ho.2.1 ho.2.2)
  funext r
  simp only [list12Cost,hn,and_false,if_false]

variable [NeZero n]

theorem fill15_rule (hc : List12PureHyp 3 α h) (ha : 1 < α) :
    List12Best n α h r ↔
      List12Slot (min n (band15Cap α h)) h r ∧
      ∀ s, List12Slot (min n (band15Cap α h)) h s →
        list12Endpoints α h r ≤ list12Endpoints α h s := by
  have eq : List12Best n α h r ↔ List12Win n α h r := by
    unfold List12Best List12Win
    simp only [list12_entry,fill15_cost hc ha]
  rw [eq,band15_win ha,List12Win,fill15_cost hc ha]

theorem fill15_law (hc : List12PureHyp 3 α h) (ha : 1 < α)
    {p : Fin n → ℝ} (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
      let r := (positiveSupport p).card
      let d := min n (band15Cap α h)
      List12Slot d h r ∧ (∀ s, List12Slot d h s →
        list12Endpoints α h r ≤ list12Endpoints α h s) ∧
        gaussianWidth p = list12Endpoints α h r := by
  rw [list12_test ha hp he,band15_win ha,List12Win,fill15_cost hc ha]
  exact and_assoc

end Selection