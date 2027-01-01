import Orbit12Upper
import Orbit12Lower

/-! The two sorted paths have the same strict transfer pattern.
The top gains start at the old maximum, and all other gains end
below every decreased entry. The new support contains the old one. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {p q : Fin n → ℝ} {i j : Fin n} {E A : ℝ}

structure Orbit12Split (p q : Fin n → ℝ) : Prop where
  old : Law p
  new : Law q
  sorted : Antitone p
  width : gaussianWidth p = gaussianWidth q
  lead : p 0 < q 0
  sup : ∀ i, 0 < p i → 0 < q i
  back : ∀ i j, p i < q i → p i < p 0 → q j < p j → q i ≤ q j

theorem Orbit12High.split (T : Orbit12High p) (U : Orbit12High q)
    (hw : gaussianWidth p = gaussianWidth q) (ht : p 0 < q 0) :
    Orbit12Split p q :=
  ⟨T.law,U.law,T.sorted,hw,ht,fun k _ => U.pos k,
    fun k l h h' _ => T.raise U hw ht.le k h h' l⟩

theorem Orbit12Low.split (T : Orbit12Low p i A) (U : Orbit12Low q j E)
    (hw : gaussianWidth p = gaussianWidth q) (ht : p 0 < q 0) :
    Orbit12Split p q := by
  have hne : p ≠ q := fun h => ht.ne (congrFun h 0)
  have hij : i ≤ j := le_of_not_gt fun h => h.ne' (T.gain U hne hw ht.le h.le).2
  have hj : p j < q j := by
    rcases hij.eq_or_lt with h|h
    · subst j;exact (T.gain U hne hw ht.le le_rfl).1
    exact (le_of_not_gt fun h' => h.not_le (T.last j h')).trans_lt U.core.pos
  have hs (k) (hk : 0 < p k) : 0 < q k :=
    U.core.pos.trans_le (U.sorted ((T.last k hk).trans hij))
  refine ⟨T.law,U.law,T.sorted,hw,ht,hs,?_⟩
  intro a b ha ha' hb
  have hb' : b ≠ j := by rintro rfl;exact hb.asymm hj
  have hb0 : b ≠ 0 := by rintro rfl;exact hb.asymm ht
  have ha0 : a ≠ 0 := fun h => ha'.ne (congrArg p h)
  rw [U.core.center b (hs b ((U.law.1 b).trans_lt hb)) hb0 hb']
  by_cases h : a = j
  · subst a;exact U.core.lower
  exact (U.core.center a ((T.law.1 a).trans_lt ha) ha0 h).le

namespace Orbit12Split

theorem head (T : Orbit12Split p q) : 0 < p 0 := by
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (support_pos T.old)
  exact (mem_positiveSupport.mp hk).trans_le (T.sorted (orbit12_zero_le k))

theorem tail (T : Orbit12Split p q) : ∃ i, p i < q i ∧ p i < p 0 := by
  by_contra! h
  have hs (k) (hk : 0 < q k) : 0 < p k := by
    rcases lt_or_ge (p k) (q k) with hl|hl
    · exact T.head.trans_le (h k hl)
    exact hk.trans_le hl
  have hne : p ≠ q := fun e => T.lead.ne (congrFun e 0)
  obtain ⟨a,b,ha,_,hl⟩ := orbit12_exchange T.old T.new hne hs T.width
  exact hl.not_le ((T.sorted (orbit12_zero_le b)).trans (h a ha))

theorem loss (T : Orbit12Split p q) : ∃ j, q j < p j := by
  by_contra! h
  have hsum : ∑ i, p i < ∑ i, q i :=
    Finset.sum_lt_sum (fun i _ => h i) ⟨0,Finset.mem_univ _,T.lead⟩
  rw [T.old.2,T.new.2] at hsum
  exact lt_irrefl _ hsum

end Orbit12Split
end Selection
