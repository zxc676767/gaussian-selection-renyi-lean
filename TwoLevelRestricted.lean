import TwoLevelCount

/-! The full-support slice of the two-level classification. At maximal
entropy it consists of the uniform law. In the open entropy range each
possible number k of largest atoms contributes one sorted law. -/
noncomputable section
open Finset
namespace Selection
variable {n k r : ℕ} {p : Fin n → ℝ} {α h : ℝ}

def fullList (n : ℕ) (α h : ℝ) : Set (Fin n → ℝ) :=
  {p | p ∈ twoList n α h ∧ ∀ i, 0 < p i}

def fullLabels (n : ℕ) (h : ℝ) : Finset ℕ :=
  if h = Real.log n then {n} else if h < Real.log n then lowLabels n h else ∅

theorem mem_fullLabels (hn : 0 < n) :
    k ∈ fullLabels n h ↔ twoIndex n h (k,n) := by
  change _ ↔ 0 < k ∧ k ≤ n ∧ n ≤ n ∧
    ((k = n ∧ h = Real.log k) ∨ (Real.log k < h ∧ h < Real.log n))
  unfold fullLabels
  split
  next he =>
    rw [mem_singleton]
    constructor
    · rintro rfl
      exact ⟨hn,le_rfl,le_rfl,.inl ⟨rfl,he⟩⟩
    · rintro ⟨_,_,_,⟨hk,_⟩|⟨_,hi⟩⟩
      · exact hk
      exact (hi.ne he).elim
  next he =>
    split
    next hi =>
      rw [lowLabels,mem_filter,mem_Icc]
      constructor
      · rintro ⟨⟨hk,hkn⟩,lo⟩
        exact ⟨hk,hkn,le_rfl,.inr ⟨lo,hi⟩⟩
      rintro ⟨hk,hkn,_,⟨rfl,hlog⟩|⟨lo,_⟩⟩
      · exact (he hlog).elim
      exact ⟨⟨hk,hkn⟩,lo⟩
    next hi =>
      constructor
      · simp
      rintro ⟨_,_,_,⟨rfl,hlog⟩|⟨_,hlt⟩⟩
      · exact (he hlog).elim
      exact (hi hlt).elim

theorem support_all_iff :
    (∀ i, 0 < p i) ↔ (positiveSupport p).card = n := by
  have he : (∀ i, 0 < p i) ↔ positiveSupport p = univ := by
    simp only [eq_univ_iff_forall,mem_positiveSupport]
  rw [he]
  constructor
  · intro h
    simp [h]
  intro hc
  exact eq_univ_of_card _ (by simpa using hc)

theorem fullLabel_realized (hn : 0 < n) (hα : 1 < α) (hk : k ∈ fullLabels n h) :
    ∃! p ∈ fullList n α h, TwoPattern p k (n-k) := by
  have hi := (mem_fullLabels hn).mp hk
  obtain ⟨p,⟨hp,ht⟩,hu⟩ := twoIndex_realized hα hi
  have hf := support_all_iff.mpr (ht.support_card.trans (Nat.add_sub_of_le hi.2.1))
  exact ⟨p,⟨⟨hp,hf⟩,ht⟩,fun q hq => hu q ⟨hq.1.1,hq.2⟩⟩

theorem fullLabel_unique (hn : 0 < n) (hα : 1 < α) (hp : p ∈ fullList n α h) :
    ∃! k ∈ fullLabels n h, TwoPattern p k (n-k) := by
  obtain ⟨⟨k,r⟩,⟨hi,ht⟩,hu⟩ := twoIndex_unique hα hp.1
  have hr : r = n := (Nat.add_sub_of_le hi.2.1).symm.trans
    (ht.support_card.symm.trans (support_all_iff.mp hp.2))
  subst r
  refine ⟨k,⟨(mem_fullLabels hn).mpr hi,ht⟩,?_⟩
  rintro l ⟨hl,hq⟩
  exact congrArg Prod.fst (hu (l,n) ⟨(mem_fullLabels hn).mp hl,hq⟩)

theorem fullList_count (hn : 0 < n) (hα : 1 < α) (h : ℝ) :
    Nat.card ↥(fullList n α h) = (fullLabels n h).card := by
  let ind := ↥(fullLabels n h)
  have hex (i : ind) := fullLabel_realized hn hα i.property
  let f : ind → ↥(fullList n α h) := fun i =>
    ⟨(hex i).exists.choose,(hex i).exists.choose_spec.1⟩
  have hf (i : ind) : TwoPattern (f i).val i.val (n-i.val) := (hex i).exists.choose_spec.2
  have hinj : Function.Injective f := by
    intro i j he
    have hj := hf j
    rw [← he] at hj
    exact Subtype.ext ((fullLabel_unique hn hα (f i).property).unique
      ⟨i.property,hf i⟩ ⟨j.property,hj⟩)
  have hsur : Function.Surjective f := by
    intro p
    obtain ⟨k,⟨hk,ht⟩,_⟩ := fullLabel_unique hn hα p.property
    let i : ind := ⟨k,hk⟩
    exact ⟨i,Subtype.ext ((hex i).unique ⟨(f i).property,hf i⟩ ⟨p.property,ht⟩)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj,hsur⟩)]
  change Nat.card ↥(fullLabels n h) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]


theorem lowLabels_interval (hn : 0 < n) (hh : h ≤ Real.log n) :
    lowLabels n h = Icc 1 (⌈Real.exp h⌉₊ - 1) := by
  have hc := Nat.ceil_le.mpr ((Real.le_log_iff_exp_le (Nat.cast_pos.mpr hn)).mp hh)
  have hc' : 0 < ⌈Real.exp h⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos h)
  ext j
  rw [lowLabels,mem_filter,mem_Icc,mem_Icc]
  constructor
  · rintro ⟨⟨hj,_⟩,he⟩
    have hl := Nat.lt_ceil.mpr ((Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr hj)).mp he)
    exact ⟨hj,by omega⟩
  rintro ⟨hj,he⟩
  exact ⟨⟨hj,by omega⟩,(Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr hj)).mpr
    (Nat.lt_ceil.mp (by omega))⟩

theorem fullList_exact_count (hn : 0 < n) (hα : 1 < α) (hh : h ≤ Real.log n) :
    Nat.card ↥(fullList n α h) =
      if h = Real.log n then 1 else ⌈Real.exp h⌉₊ - 1 := by
  rw [fullList_count hn hα,fullLabels]
  split
  · exact card_singleton _
  next he =>
    rw [if_pos (lt_of_le_of_ne hh he),lowLabels_interval hn hh,Nat.card_Icc]
    omega

/-- The full support, one-large law in the open range. -/
theorem unique_Q (hn : 0 < n) (hα : 1 < α) (hh : 0 < h) (hu : h < Real.log n) :
    ∃! p ∈ fullList n α h, TwoPattern p 1 (n-1) := by
  apply fullLabel_realized hn hα
  apply (mem_fullLabels hn).mpr
  exact ⟨Nat.zero_lt_one,hn,le_rfl,.inr ⟨by simpa using hh,hu⟩⟩

end Selection
