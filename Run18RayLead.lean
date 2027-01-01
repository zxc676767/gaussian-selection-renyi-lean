import Orbit12Sorted
import Run18PolyFinal

/-! A one-leader law of fixed width is determined by extremality
of its leading probability. This argument only uses the exchange
result and also compares to laws with missing labels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {p q : Fin n → ℝ} {a b w : ℝ}

theorem ray18_exchange (hp : Law p) (hq : Law q)
    (hs : Antitone p) (ht : TwoPattern p 1 (n-1))
    (hw : gaussianWidth p = gaussianWidth q) (hh : p 0 ≤ q 0) : p = q := by
  have hn := NeZero.pos n
  have hf := support_all_iff.mpr (ht.support_card.trans (by omega : 1+(n-1)=n))
  by_contra h
  obtain ⟨i,j,_,hj,hij⟩ := orbit12_exchange hp hq h (fun k _ => hf k) hw
  obtain ⟨x,y,T⟩ := ht
  have hl (k) : p k = x ∨ p k = y :=
    (T.2.2.2.2 k).imp_right fun h' => h'.resolve_right (hf k).ne'
  have he : p j = x := by
    rcases hl j with h'|h'
    · exact h'
    rcases hl i with hi|hi
    · exact False.elim (T.2.1.asymm (hi.symm.trans_lt (hij.trans_eq h')))
    exact False.elim (hij.ne (hi.trans h'.symm))
  have hz : p 0 = x := (hl 0).resolve_right fun h' =>
    T.2.1.not_le (he.symm.trans_le ((hs (orbit12_zero_le j)).trans_eq h'))
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp T.2.2.1
  have hu (l) (h' : p l = x) : l = k := by
    have hm := mem_massClass.mpr h'
    rwa [hk,Finset.mem_singleton] at hm
  have h0 := (hu _ he).trans (hu _ hz).symm
  rw [h0] at hj
  exact hj.not_le hh

theorem ray18_move (ha : 1 < a) (hab : a < b) (hw : 0 < w)
    (hp : Orbit12Winner true a w p) (ht : TwoPattern p 1 (n-1))
    (hq : Orbit12Winner true b w q) : orbit12Sort p = orbit12Sort q :=
  ray18_exchange hp.sort.1 hq.sort.1 (orbit12_sorted p) (ht.perm _)
    (hp.sort.2.1.trans hq.sort.2.1.symm) (orbit12_upper_order hw ha hab hp hq).1

end Selection
