import TwoLevelGrid

/-! A finite rectangle of integer indices and an optional diagonal cell.
Counting these cells requires just comparisons with log j, j = 1,...,n. -/
noncomputable section
open Finset
namespace Selection

def lowLabels (n : ℕ) (h : ℝ) :=
  (Icc 1 n).filter (fun j : ℕ => Real.log j < h)

def highLabels (n : ℕ) (h : ℝ) :=
  (Icc 1 n).filter (fun j : ℕ => h < Real.log j)

def equalLabels (n : ℕ) (h : ℝ) :=
  (Icc 1 n).filter (fun j : ℕ => h = Real.log j)

def twoGrid (n : ℕ) (h : ℝ) : Finset (ℕ × ℕ) :=
  (lowLabels n h ×ˢ highLabels n h) ∪ (equalLabels n h).image (fun j => (j,j))

theorem mem_twoGrid {n : ℕ} {h : ℝ} {b : ℕ × ℕ} :
    b ∈ twoGrid n h ↔ twoIndex n h b := by
  obtain ⟨k,r⟩ := b
  simp only [twoGrid,lowLabels,highLabels,equalLabels,mem_union,mem_product,mem_filter,
    mem_Icc,mem_image,Prod.mk.injEq,twoIndex]
  constructor
  · rintro (⟨⟨⟨hk,_⟩,lo⟩,⟨⟨hr,hn⟩,hi⟩⟩|⟨j,⟨⟨hj,hn⟩,he⟩,rfl,rfl⟩)
    · have hol := Real.exp_lt_exp.mpr (lo.trans hi)
      rw [Real.exp_log (Nat.cast_pos.mpr hk), Real.exp_log (Nat.cast_pos.mpr hr)] at hol
      exact ⟨hk,(Nat.cast_lt.mp hol).le,hn,Or.inr ⟨lo,hi⟩⟩
    exact ⟨hj,le_rfl,hn,Or.inl ⟨rfl,he⟩⟩
  rintro ⟨hk,hkr,hn,⟨rfl,he⟩|⟨lo,hi⟩⟩
  · exact Or.inr ⟨_,⟨⟨hk,hn⟩,he⟩,rfl,rfl⟩
  exact Or.inl ⟨⟨⟨hk,hkr.trans hn⟩,lo⟩,⟨⟨le_trans hk hkr,hn⟩,hi⟩⟩

theorem equalLabels_le (n : ℕ) (h : ℝ) : (equalLabels n h).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  simp only [equalLabels,mem_filter,mem_Icc] at hi hj
  have he := congrArg Real.exp (hi.2.symm.trans hj.2)
  rw [Real.exp_log (Nat.cast_pos.mpr hi.1.1),Real.exp_log (Nat.cast_pos.mpr hj.1.1)] at he
  exact Nat.cast_injective he

theorem twoGrid_card (n : ℕ) (h : ℝ) :
    (twoGrid n h).card = (lowLabels n h).card * (highLabels n h).card +
      (equalLabels n h).card := by
  have hd : Disjoint (lowLabels n h ×ˢ highLabels n h)
      ((equalLabels n h).image (fun j => (j,j))) := by
    apply disjoint_left.mpr
    intro b hb he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨hi,hj⟩ := mem_product.mp hb
    exact lt_asymm (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hf : Function.Injective (fun j : ℕ => (j,j)) :=
    fun _ _ e => congrArg Prod.fst e
  rw [twoGrid, card_union_of_disjoint hd, card_product, card_image_of_injective _ hf]

theorem twoList_card (n : ℕ) {α : ℝ} (hα : 1 < α) (h : ℝ) :
    Nat.card ↥(twoList n α h) = (lowLabels n h).card * (highLabels n h).card +
      (equalLabels n h).card := by
  obtain ⟨e,_⟩ := twoIndex_bijection n hα h
  have he : {b | twoIndex n h b} = (↑(twoGrid n h) : Set (ℕ × ℕ)) := by
    ext b
    exact mem_twoGrid.symm
  rw [← twoGrid_card, ← Nat.card_congr e]
  change Nat.card ↥{b | twoIndex n h b} = _
  rw [he]
  change Nat.card ↥(twoGrid n h) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

end Selection
