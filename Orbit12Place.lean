import Orbit12Uniform

/-! Relabel a smaller law into a prescribed face, with a largest
coordinate assigned to a prescribed label. -/
noncomputable section
open Finset
namespace Selection

variable {n : ℕ} {p q : Fin n → ℝ} {i j : Fin n}

theorem orbit12_place (hp : Law p) (hij : i ≠ j) (hi : 0 < q i) (hj : 0 < q j)
    (hs : (positiveSupport p).card < (positiveSupport q).card) :
    ∃ r : Fin n → ℝ, Law r ∧ SameMasses p r ∧ r j = 0 ∧
      (∀ k, 0 < r k → 0 < q k) ∧ ∀ k, r k ≤ r i := by
  have hpos := support_pos hp
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image (positiveSupport p) p (card_pos.mp hpos)
  let B := (positiveSupport q).erase j
  have hB : B.card = (positiveSupport q).card - 1 :=
    card_erase_of_mem (mem_positiveSupport.mpr hj)
  have hiB : i ∈ B := mem_erase.mpr ⟨hij,mem_positiveSupport.mpr hi⟩
  obtain ⟨t,ht,htc⟩ := exists_subset_card_eq (s := B.erase i)
    (n := (positiveSupport p).card - 1) (by rw [card_erase_of_mem hiB,hB]; omega)
  let s := insert i t
  have hsB : s ⊆ B := insert_subset hiB (ht.trans (erase_subset _ _))
  have hit : i ∉ t := fun h => (mem_erase.mp (ht h)).1 rfl
  have hs' : s.card = (positiveSupport p).card := by
    rw [show s = insert i t from rfl,card_insert_of_not_mem hit,htc]
    omega
  have hi' : i ∈ s := mem_insert_self _ _
  let e₀ : ↥(positiveSupport p) ≃ ↥s := Fintype.equivOfCardEq (by simp [hs'])
  let e := e₀.trans (Equiv.swap (e₀ ⟨a,ha⟩) (⟨i,hi'⟩ : ↥s))
  have he : e ⟨a,ha⟩ = ⟨i,hi'⟩ := by simp [e]
  let r := fun l => if hl : l ∈ s then p (e.symm ⟨l,hl⟩) else 0
  have hr (l : ↥s) : r l = p (e.symm l) := by simp [r,l.property]
  have hr' (l) (hl : l ∈ s) : 0 < r l := by
    rw [show r l = p (e.symm ⟨l,hl⟩) from hr ⟨l,hl⟩]
    exact mem_positiveSupport.mp (e.symm _).property
  have hz (l) (hl : l ∉ s) : r l = 0 := by simp [r,hl]
  have hri : r i = p a := by
    rw [show r i = p (e.symm ⟨i,hi'⟩) from hr ⟨i,hi'⟩,←he,e.symm_apply_apply]
  have heq : positiveSupport r = s := by
    ext l
    rw [mem_positiveSupport]
    exact ⟨fun h => Classical.byContradiction fun hf => h.ne' (hz l hf),hr' l⟩
  refine ⟨r,⟨?_,?_⟩,?_,hz _ (fun h => (mem_erase.mp (hsB h)).1 rfl),?_,?_⟩
  · intro l
    by_cases h : l ∈ s
    · exact (hr' l h).le
    exact (hz l h).ge
  · rw [← sum_subset (subset_univ s) (fun l _ hl => hz l hl),← Finset.sum_attach s r]
    have hv := e.symm.sum_comp (fun k => p k)
    simp_rw [←hr] at hv
    exact hv.trans ((rank_sum_attach hp p (fun _ h => h)).symm.trans hp.2)
  · unfold SameMasses
    rw [heq]
    exact ⟨e,fun k => by rw [hr,e.symm_apply_apply]⟩
  · intro l hl
    have hls : l ∈ s := heq ▸ mem_positiveSupport.mpr hl
    exact mem_positiveSupport.mp (mem_erase.mp (hsB hls)).2
  intro l
  by_cases hl : l ∈ s
  · rw [hri,show r l = p (e.symm ⟨l,hl⟩) from hr ⟨l,hl⟩]
    exact hmax _ (e.symm _).property
  exact (hz l hl).trans_le (hr' i hi').le

end Selection
