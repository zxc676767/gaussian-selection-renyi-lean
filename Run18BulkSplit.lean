import Run18MixLaw

/-! Split a full-support law at any nonempty proper set
of labels. The component laws keep the original alphabet. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {u : Fin n → ℝ}

theorem bulk18_split (hu : Law u) (hp : ∀ l, 0 < u l)
    (P : Fin n → Prop) [DecidablePred P] (hi : ∃ i, P i) (hk : ∃ k, ¬P k) :
    ∃ (b : ℝ) (p q : Fin n → ℝ), b ∈ Ioo (0:ℝ) 1 ∧ Law p ∧ Law q ∧
      Disjoint (positiveSupport p) (positiveSupport q) ∧ u = mix18P b p q ∧
      (∀ i, P i → b*p i = u i ∧ q i = 0) ∧
      (∀ i, ¬P i → (1-b)*q i = u i ∧ p i = 0) := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨k,hk⟩ := hk
  let f (l) := if P l then u l else 0
  let g (l) := if P l then 0 else u l
  have hf (l) : 0 ≤ f l := by unfold f; split <;> simp [hu.1]
  have hg (l) : 0 ≤ g l := by unfold g; split <;> simp [hu.1]
  let b := ∑ l, f l
  have hb : 0 < b := lt_of_lt_of_le (by simpa [f,hi] using hp i : 0 < f i)
    (Finset.single_le_sum (f := f) (fun l _ => hf l) (Finset.mem_univ _))
  have ha : (∑ l, g l) = 1-b := by
    rw [eq_sub_iff_add_eq,← hu.2]
    unfold b
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => by unfold g f;split <;> simp)
  have hc : 0 < 1-b := by
    rw [← ha]
    exact lt_of_lt_of_le (by simpa [g,hk] using hp k : 0 < g k)
      (Finset.single_le_sum (f := g) (fun l _ => hg l) (Finset.mem_univ _))
  let p (l) := f l / b
  let q (l) := g l / (1-b)
  have he (l) (h : P l) : b*p l = u l ∧ q l = 0 := by
    simp [p,q,f,g,h,mul_div_cancel₀ _ hb.ne']
  have ht (l) (h : ¬P l) : (1-b)*q l = u l ∧ p l = 0 := by
    simp [p,q,f,g,h,mul_div_cancel₀ _ hc.ne']
  refine ⟨b,p,q,⟨hb,sub_pos.mp hc⟩,⟨fun l => div_nonneg (hf l) hb.le,?_⟩,
    ⟨fun l => div_nonneg (hg l) hc.le,?_⟩,?_,?_,he,ht⟩
  · unfold p
    rw [← Finset.sum_div]
    exact div_self hb.ne'
  · unfold q
    rw [← Finset.sum_div,ha,div_self hc.ne']
  · apply Finset.disjoint_left.mpr
    intro l hl hr
    by_cases h : P l
    · exact (mem_positiveSupport.mp hr).ne' (he l h).2
    exact (mem_positiveSupport.mp hl).ne' (ht l h).2
  funext l
  by_cases h : P l
  · simp only [mix18P,(he l h).1,(he l h).2,mul_zero,add_zero]
  simp only [mix18P,(ht l h).1,(ht l h).2,mul_zero,zero_add]

end Selection
