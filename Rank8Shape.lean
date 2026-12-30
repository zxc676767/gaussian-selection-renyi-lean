import Rank8Split
import RepeatLabel

noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h a T η : ℝ} {i j k : Fin n}

def rankUpper (p : Fin n → ℝ) :=
  (positiveMasses p).card ≤ 2 ∧ ∀ i j, p i < p j → ¬MassRepeated p (p j)

def rankAbove (p : Fin n → ℝ) (k : Fin n) :=
  (positiveSupport p).filter (fun i => p k < p i)

theorem rank_two_labels {x y : ℝ}
    (h : ∀ i, 0 < p i → p i = x ∨ p i = y) :
    (positiveMasses p).card ≤ 2 := by
  have hh : positiveMasses p ⊆ {x,y} := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_positiveMasses.mp hz
    simpa using h i hi
  exact (card_le_card hh).trans ((card_insert_le _ _).trans (by simp))

theorem rank_upper_pair (hk : ∀ i, 0 < p i → p k ≤ p i)
    (hp : ∀ i, 0 < p i) (hn : ¬ rankUpper p) :
    ∃ i j, p k < p j ∧ p j ≤ p i ∧ i ≠ j ∧ ∀ l ∈ rankAbove p k, p j ≤ p l := by
  have ht : (rankAbove p k).Nonempty := by
    by_contra hf
    have eq (i : Fin n) : p i = p k := le_antisymm (le_of_not_gt fun hg =>
      hf ⟨i,mem_filter.mpr ⟨mem_positiveSupport.mpr (hp i),hg⟩⟩) (hk i (hp i))
    exact hn ⟨rank_two_labels (y := p k) (fun i _ => Or.inl (eq i)),
      fun i j hij => (hij.ne ((eq i).trans (eq j).symm)).elim⟩
  obtain ⟨j,hj,hl⟩ := exists_min_image (rankAbove p k) p ht
  by_contra hf
  have eq (i : Fin n) (hi : p k < p i) : i = j := by
    by_contra hne
    exact hf ⟨i,j,(mem_filter.mp hj).2,
      hl i (mem_filter.mpr ⟨mem_positiveSupport.mpr (hp i),hi⟩),hne,hl⟩
  apply hn
  constructor
  · apply rank_two_labels (x := p k) (y := p j)
    intro i hi
    rcases (hk i hi).eq_or_lt with h|h
    · exact Or.inl h.symm
    exact Or.inr (congrArg p (eq i h))
  intro i l hil hr
  obtain ⟨a,b,hne,ha,hb⟩ := hr
  have ht := (hk i (hp i)).trans_lt hil
  exact hne ((eq a (ht.trans_eq ha.symm)).trans (eq b (ht.trans_eq hb.symm)).symm)

theorem rank_lower_pair (hp : Law p) (hk : ∀ i, 0 < p i → p k ≤ p i)
    (hn : ¬smallEnd p) :
    ∃ i j, 0 < p j ∧ p k ≤ p j ∧ p j < p i ∧ j ≠ k ∧
      ∀ l ∈ (positiveSupport p).erase k, p j ≤ p l := by
  let s := (positiveSupport p).erase k
  have ht : s.Nonempty := by
    by_contra hf
    have eq (i : Fin n) (hi : 0 < p i) : i = k := by
      by_contra h
      exact hf ⟨i,mem_erase.mpr ⟨h,mem_positiveSupport.mpr hi⟩⟩
    apply hn
    apply smallEnd_of_no_repeat hp
    · exact rank_two_labels (y := p k) (fun i hi => Or.inl (congrArg p (eq i hi)))
    exact fun i j _ hi hij he _ => hij ((eq i hi).trans (eq j (hi.trans_eq he)).symm)
  obtain ⟨j,hj,hl⟩ := exists_min_image s p ht
  obtain ⟨hne,hm⟩ := mem_erase.mp hj
  have hj' := mem_positiveSupport.mp hm
  by_contra hf
  have hle (i : Fin n) : p i ≤ p j := le_of_not_gt fun h =>
    hf ⟨i,j,hj',hk j hj',h,hne,hl⟩
  have heq (i : Fin n) (hi : 0 < p i) (h : i ≠ k) : p i = p j :=
    le_antisymm (hle i) (hl i (mem_erase.mpr ⟨h,mem_positiveSupport.mpr hi⟩))
  apply hn
  apply smallEnd_of_no_repeat hp
  · apply rank_two_labels (x := p k) (y := p j)
    intro i hi
    by_cases h : i = k
    · exact Or.inl (congrArg p h)
    exact Or.inr (heq i hi h)
  intro a b l ha hne hab hal
  have hlt := hal.trans_le (hle l)
  by_cases h : a = k
  · exact (hab.symm.trans_lt hlt).ne (heq b (ha.trans_eq hab) (h ▸ hne.symm))
  exact hlt.ne (heq a ha h)

end Selection
