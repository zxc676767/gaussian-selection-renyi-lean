import Run18MixTwo
import Run18MixStep

/-! The exact binary value and all equality cases in the sharp
Shannon bound for actual finite Gaussian width. -/
noncomputable section
open Set Real
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {i j : Fin n} {b : ℝ}

theorem mix18_binary (hij : i ≠ j) (hb : b ∈ Ioo (0:ℝ) 1) :
    gaussianWidth (mix18P b (Pi.single i 1) (Pi.single j 1)) = √2 * bin18G b ∧
    mix18H (mix18P b (Pi.single i 1) (Pi.single j 1)) = bin18H b := by
  obtain ⟨hi,hi'⟩ := mix18_atom i
  obtain ⟨hj,hj'⟩ := mix18_atom j
  have hd : Disjoint (positiveSupport (Pi.single i (1:ℝ)))
      (positiveSupport (Pi.single j (1:ℝ))) := by rw [hi',hj'];simp [hij.symm]
  obtain ⟨hw,hh⟩ := mix18_vertex hi (by rw [hi',Finset.card_singleton])
  obtain ⟨hw',hh'⟩ := mix18_vertex hj (by rw [hj',Finset.card_singleton])
  refine ⟨le_antisymm ?_ (mix18_two_lower hij hb),?_⟩
  · simpa only [hw,hw',mul_zero,add_zero,zero_add] using mix18_group hi hj hd hb
  simpa only [hh,hh',mul_zero,add_zero,zero_add] using mix18_chain hi hj hd hb

theorem mix18_pair (hp : Law p) (hs : (positiveSupport p).card = 2)
    (hi : i ∈ positiveSupport p) :
    gaussianWidth p = √2 * bin18G (p i) ∧ mix18H p = bin18H (p i) := by
  have h : 1 < (positiveSupport p).card := by omega
  obtain ⟨q,hq,hc,hd,he⟩ := mix18_remove hp h hi
  obtain ⟨j,rfl⟩ := mix18_point hq (by rw [hc,Finset.card_erase_of_mem hi];omega)
  have hij : i ≠ j := by
    rw [(mix18_atom i).2,(mix18_atom j).2] at hd
    simpa using hd.symm
  obtain ⟨h1,h2⟩ := mix18_binary hij (mix18_interval hp h hi)
  exact ⟨(congrArg gaussianWidth he).trans h1,(congrArg mix18H he).trans h2⟩

omit [NeZero n] in
theorem mix18_count (hp : Law p) (h : ∀ i ∈ positiveSupport p, p i = 1/2) :
    (positiveSupport p).card = 2 := by
  have he := (Finset.sum_congr rfl h).symm.trans (sum_positiveSupport hp)
  rw [Finset.sum_const,nsmul_eq_mul] at he
  have hh : ((positiveSupport p).card : ℝ) = 2 := by linarith only [he]
  exact_mod_cast hh

theorem mix18_shannon (hp : Law p) :
    gaussianWidth p ≤ bin18Lambda * mix18H p ∧
    (gaussianWidth p = bin18Lambda * mix18H p ↔
      (positiveSupport p).card = 1 ∨
      ((positiveSupport p).card = 2 ∧ ∀ i ∈ positiveSupport p, p i = 1/2)) := by
  refine ⟨mix18_linear hp,?_,?_⟩
  · intro he
    by_cases h : (positiveSupport p).card = 1
    · exact Or.inl h
    have hv := support_pos hp
    have ht := mix18_half hp (by omega) he
    exact Or.inr ⟨mix18_count hp ht,ht⟩
  rintro (hs|⟨hs,hh⟩)
  · obtain ⟨hu,hv⟩ := mix18_vertex hp hs
    rw [hu,hv,mul_zero]
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (support_pos hp)
  obtain ⟨hu,hv⟩ := mix18_pair hp hs hk
  rw [hu,hv,hh _ hk]
  exact (bin18_chord (p := 1/2) (by constructor <;> norm_num)).2.mpr (Or.inr (Or.inl rfl))

end Selection
