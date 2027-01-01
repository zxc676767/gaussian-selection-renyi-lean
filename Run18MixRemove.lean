import Run18MixVertex

/-! Peel one positive coordinate and renormalize the remainder on the
original alphabet. The support loses exactly that coordinate. -/
noncomputable section
open Set
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {i : Fin n}

theorem mix18_interval (hp : Law p) (h : 1 < (positiveSupport p).card)
    (hi : i ∈ positiveSupport p) : p i ∈ Ioo (0:ℝ) 1 := by
  have he := Finset.sum_erase_add _ p hi
  rw [sum_positiveSupport hp] at he
  have hn : ((positiveSupport p).erase i).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi];omega)
  have hh : 0 < ∑ j ∈ (positiveSupport p).erase i, p j :=
    Finset.sum_pos (fun j hj => mem_positiveSupport.mp (Finset.mem_of_mem_erase hj)) hn
  exact ⟨mem_positiveSupport.mp hi,by linarith only [hh,he]⟩

theorem mix18_remove (hp : Law p) (h : 1 < (positiveSupport p).card)
    (hi : i ∈ positiveSupport p) :
    ∃ q, Law q ∧ positiveSupport q = (positiveSupport p).erase i ∧
      Disjoint (positiveSupport (Pi.single i (1:ℝ))) (positiveSupport q) ∧
      p = mix18P (p i) (Pi.single i 1) q := by
  have ht := sub_pos.mpr (mix18_interval hp h hi).2
  let q := fun j => (p j - (Pi.single i (p i) : Fin n → ℝ) j)/(1-p i)
  have he : q i = 0 := by simp [q]
  have hj (j) (hji : j ≠ i) : q j = p j / (1-p i) := by
    simp [q,Pi.single_eq_of_ne hji]
  have hq : Law q := by
    constructor
    · intro j
      by_cases e : j = i
      · subst j;exact he.ge
      rw [hj _ e]
      exact div_nonneg (hp.1 _) ht.le
    unfold q
    rw [←Finset.sum_div,Finset.sum_sub_distrib,hp.2]
    simpa [Pi.single_apply] using div_self ht.ne'
  have hs : positiveSupport q = (positiveSupport p).erase i := by
    ext j
    rw [mem_positiveSupport,Finset.mem_erase,mem_positiveSupport]
    by_cases e : j = i
    · subst j;simp [he]
    rw [hj _ e,lt_div_iff₀ ht,zero_mul]
    simp [e]
  refine ⟨q,hq,hs,?_,?_⟩
  · rw [(mix18_atom i).2,hs]
    simp
  funext j
  by_cases e : j = i
  · subst j;simp [mix18P,he]
  rw [mix18P,hj _ e,Pi.single_eq_of_ne e,mul_zero,zero_add,mul_div_cancel₀ _ ht.ne']

end Selection
