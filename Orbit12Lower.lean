import Orbit12Spread
import Orbit12Inner

/-! Sorted lower path, including support changes and both uniform
and two-level vertices. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {p q : Fin n → ℝ} {α w E A : ℝ} {i j : Fin n}

structure Orbit12Low (p : Fin n → ℝ) (j : Fin n) (E : ℝ) : Prop where
  law : Law p
  sorted : Antitone p
  core : Orbit12Inner p 0 j E
  last : ∀ i, 0 < p i → i ≤ j

theorem Orbit12Inner.sorted (T : Orbit12Inner p i j E) (hp : Law p) (hs : Antitone p) :
    ∃ l, Orbit12Low p l E := by
  have hn := Finset.card_pos.mp (support_pos hp)
  let l := (positiveSupport p).max' hn
  have hl : 0 < p l := mem_positiveSupport.mp ((positiveSupport p).max'_mem hn)
  have hlast (k) (hk : 0 < p k) : k ≤ l :=
    (positiveSupport p).le_max' _ (mem_positiveSupport.mpr hk)
  have hi := T.pos.trans_le (T.lower.trans T.upper)
  have hne : (0 : Fin n) ≠ l := by
    intro e
    have h (k) (hk : 0 < p k) : k = 0 := le_antisymm
      ((hlast k hk).trans_eq e.symm) (orbit12_zero_le k)
    exact T.ne ((h i hi).trans (h j T.pos).symm)
  refine ⟨l,hp,hs,⟨hne,hl,(hs (hlast j T.pos)).trans T.lower,
    T.upper.trans (hs (orbit12_zero_le i)),?_⟩,hlast⟩
  intro k hk hk0 hkl
  by_cases hki : k = i
  · subst k
    apply le_antisymm _ T.upper
    apply (hs (orbit12_zero_le i)).trans
    by_cases h : (0 : Fin n) = j
    · exact (congrArg p h).trans_le T.lower
    exact (T.center 0 (hi.trans_le (hs (orbit12_zero_le i))) (Ne.symm hk0) h).le
  by_cases hkj : k = j
  · subst k
    apply le_antisymm T.lower
    apply le_trans _ (hs (hlast j T.pos))
    by_cases h : l = i
    · exact T.upper.trans_eq (congrArg p h).symm
    exact (T.center l hl h (Ne.symm hkl)).ge
  exact T.center k hk hki hkj

theorem orbit12_low (ha : 1 < α) (hw : 0 < w) (hs : Antitone p)
    (ho : Orbit12Winner false α w p) : ∃ j E, Orbit12Low p j E := by
  have h : 1 < (positiveSupport p).card := by
    have h0 := support_pos ho.1
    by_contra! he
    exact hw.ne' (ho.2.1.symm.trans (orbit12_vertex ho.1 (by omega)))
  obtain ⟨i,j,E,T⟩ := orbit12_inner ha ho h
  obtain ⟨l,hl⟩ := T.sorted ho.1 hs
  exact ⟨l,E,hl⟩

theorem Orbit12Low.gain (T : Orbit12Low p i A) (U : Orbit12Low q j E)
    (hne : p ≠ q) (hw : gaussianWidth p = gaussianWidth q)
    (ht : p 0 ≤ q 0) (hji : j ≤ i) : p i < q i ∧ i = j := by
  have hs (k) (hk : 0 < q k) : 0 < p k :=
    T.core.pos.trans_le (T.sorted ((U.last k hk).trans hji))
  obtain ⟨a,b,ha,hb,hab⟩ := orbit12_exchange T.law U.law hne hs hw
  have hb0 : b ≠ 0 := fun h => (show p b ≤ q b by rw [h];exact ht).not_lt hb
  have hb' : p b ≤ A := by
    by_cases h : b = i
    · subst b;exact T.core.lower
    exact (T.core.center b ((U.law.1 b).trans_lt hb) hb0 h).le
  have ha0 : a ≠ 0 := by
    intro h
    subst a
    exact hab.not_le (T.sorted (orbit12_zero_le b))
  have he : a = i := by
    by_contra h
    have hq := (T.law.1 a).trans_lt ha
    exact hab.not_le (hb'.trans_eq (T.core.center a (hs a hq) ha0 h).symm)
  subst a
  exact ⟨ha,le_antisymm (U.last i (T.core.pos.trans ha)) hji⟩

theorem Orbit12Low.same (T : Orbit12Low p i A) (U : Orbit12Low q j E)
    (hw : gaussianWidth p = gaussianWidth q) (ht : p 0 = q 0) : p = q := by
  by_contra hne
  have h : i = j := by
    rcases le_total j i with h|h
    · exact (T.gain U hne hw ht.le h).2
    exact (U.gain T (Ne.symm hne) hw.symm ht.ge h).2.symm
  subst j
  exact (T.gain U hne hw ht.le le_rfl).1.asymm (U.gain T (Ne.symm hne) hw.symm ht.ge le_rfl).1

theorem Orbit12Low.spread (T : Orbit12Low p i A) (U : Orbit12Low q j E)
    (hw : gaussianWidth p = gaussianWidth q) (ht : p 0 < q 0) : Orbit12Spread p q := by
  have hne : p ≠ q := fun h => ht.ne (congrFun h 0)
  have hij : i ≤ j := le_of_not_gt fun h => h.ne' (T.gain U hne hw ht.le h.le).2
  have hj : p j < q j := by
    rcases hij.eq_or_lt with h|h
    · subst j;exact (T.gain U hne hw ht.le le_rfl).1
    exact (le_of_not_gt fun h' => h.not_le (T.last j h')).trans_lt U.core.pos
  have hz (k) (h : q k = 0) : p k = 0 := by
    apply le_antisymm _ (T.law.1 k)
    apply le_of_not_gt
    intro h'
    exact U.core.pos.not_le ((U.sorted ((T.last k h').trans hij)).trans_eq h)
  have hE := U.core.pos.trans_le U.core.lower
  have hA : E < p 0 := by
    refine orbit12_under T.law U.law T.sorted ht ?_
    intro k hk
    by_cases h : k = 0
    · subst k;exact ht.le
    by_cases h' : k = j
    · subst k;exact hj.le
    rcases (U.law.1 k).eq_or_lt with hq|hq
    · exact (hz k hq.symm).trans_le hq.le
    exact False.elim (hk.ne (U.core.center k hq h h'))
  refine ⟨T.law,U.law,ht,E,hE,hA,?_⟩
  intro F h1 h2 h3
  have h0 := h3 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨0,Finset.mem_univ _,h0⟩
  by_cases h : k = 0
  · subst k;exact h0.le
  by_cases h' : k = j
  · subst k
    exact (h1 ⟨T.law.1 _,hj.le.trans U.core.lower⟩ ⟨U.core.pos.le,U.core.lower⟩ hj).le
  rcases (U.law.1 k).eq_or_lt with hq|hq
  · rw [hz k hq.symm,←hq]
  rw [U.core.center k hq h h']
  exact orbit12_interp_peak hE hA h1 h2 (T.law.1 k) (T.sorted (orbit12_zero_le k))

end Selection
