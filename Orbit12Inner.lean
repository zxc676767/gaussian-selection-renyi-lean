import Orbit12Uniform

/-! On a lower extremal law, after removing one largest and one
smallest positive label the remaining positive labels are equal. -/
noncomputable section
open Real Set Finset Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {α w : ℝ} {p : Fin n → ℝ}

structure Orbit12Inner (p : Fin n → ℝ) (i j : Fin n) (E : ℝ) : Prop where
  ne : i ≠ j
  pos : 0 < p j
  lower : p j ≤ E
  upper : E ≤ p i
  center : ∀ k, 0 < p k → k ≠ i → k ≠ j → p k = E

theorem orbit12_not_four {i j k l : Fin n} (hc : (positiveMasses p).card ≤ 3)
    (hj : 0 < p j) (hjk : p j < p k) (hkl : p k < p l) (hli : p l < p i) : False := by
  have hk := hj.trans hjk
  have hl := hk.trans hkl
  have h1 : ({p j,p k,p l,p i} : Finset ℝ) ⊆ positiveMasses p := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨mem_positiveMasses.mpr ⟨j,hj,rfl⟩,mem_positiveMasses.mpr ⟨k,hk,rfl⟩,
      mem_positiveMasses.mpr ⟨l,hl,rfl⟩,mem_positiveMasses.mpr ⟨i,hl.trans hli,rfl⟩⟩
  have h2 := (card_le_card h1).trans hc
  simp [hjk.ne,hkl.ne,hli.ne,(hjk.trans hkl).ne,(hkl.trans hli).ne,
    (hjk.trans (hkl.trans hli)).ne] at h2

variable [NeZero n]

theorem orbit12_inner (ha : 1 < α) (ho : Orbit12Winner false α w p)
    (hs : 1 < (positiveSupport p).card) :
    ∃ i j E, Orbit12Inner p i j E := by
  obtain ⟨_,hop⟩ := (orbit12_dual ha).mp ho
  have hm : IsLocalMinOn gaussianWidth (full10Face α (entropy α p) p) p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hop.2.2 q ⟨hq.1,hq.2.1⟩
  obtain ⟨hc,hpair,htr⟩ := (theorem21 ha ho.1 rfl).minimum hm
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (positiveSupport p) p
    (card_pos.mp (support_pos ho.1))
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image ((positiveSupport p).erase i) p
    (card_pos.mp (by rw [card_erase_of_mem hi];omega))
  obtain ⟨hji,hj'⟩ := mem_erase.mp hj
  have hj0 := mem_positiveSupport.mp hj'
  let T := ((positiveSupport p).erase i).erase j
  have hT (k) : k ∈ T ↔ k ≠ j ∧ k ≠ i ∧ k ∈ positiveSupport p := by
    simp [T]
  have hle (k l) (hk : k ∈ T) (hl : l ∈ T) : p k ≤ p l := by
    obtain ⟨hkj,hki,hk'⟩ := (hT k).mp hk
    obtain ⟨hlj,hli,hl'⟩ := (hT l).mp hl
    by_contra! h
    have h1 := hmin l (mem_erase.mpr ⟨hli,hl'⟩)
    have h2 := hmax k hk'
    have hl0 := mem_positiveSupport.mp hl'
    rcases h1.eq_or_lt with h1|h1 <;> rcases h2.eq_or_lt with h2|h2
    · rcases hpair l k hl0 h with h'|h'
      · exact hlj (h'.unique rfl h1)
      exact hki (h'.unique rfl h2.symm)
    · exact hlj ((htr l k i hl0 h h2).1.unique rfl h1)
    · exact hki ((htr j l k hj0 h1 h).2.unique rfl h2.symm)
    exact orbit12_not_four hc hj0 h1 h h2
  by_cases ht : T.Nonempty
  · obtain ⟨r,hr⟩ := ht
    have hri := (hT r).mp hr
    refine ⟨i,j,p r,hji.symm,hj0,hmin r (mem_erase.mpr hri.2),hmax r hri.2.2,?_⟩
    intro k hk hki hkj
    have hk' := (hT k).mpr ⟨hkj,hki,mem_positiveSupport.mpr hk⟩
    exact le_antisymm (hle k r hk' hr) (hle r k hr hk')
  refine ⟨i,j,p j,hji.symm,hj0,le_rfl,hmax j hj',?_⟩
  intro k hk hki hkj
  exact False.elim (ht ⟨k,(hT k).mpr ⟨hkj,hki,mem_positiveSupport.mpr hk⟩⟩)

end Selection
