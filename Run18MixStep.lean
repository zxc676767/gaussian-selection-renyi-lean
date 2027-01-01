import Run18MixRemove
import Run18MixGroup

/-! One induction step. If the upper bound is attained then any
chosen positive coordinate, barring a point mass, must equal one half. -/
noncomputable section
open Set Real
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ}

theorem mix18_step (hp : Law p) (h : 1 < (positiveSupport p).card)
    (ih : ∀ q : Fin n → ℝ, Law q → (positiveSupport q).card < (positiveSupport p).card →
      gaussianWidth q ≤ bin18Lambda * mix18H q)
    {i : Fin n} (hi : i ∈ positiveSupport p) :
    gaussianWidth p ≤ bin18Lambda * mix18H p ∧
      (gaussianWidth p = bin18Lambda * mix18H p → p i = 1/2) := by
  obtain ⟨q,hq,hc,hd,he⟩ := mix18_remove hp h hi
  have hb := mix18_interval hp h hi
  have hq' := ih q hq (by rw [hc,Finset.card_erase_of_mem hi];omega)
  have ha := (mix18_atom i).1
  obtain ⟨hv,hw⟩ := mix18_vertex ha (by rw [(mix18_atom i).2,Finset.card_singleton])
  have hu := (congrArg gaussianWidth he).trans_le (mix18_group ha hq hd hb)
  have hk := (congrArg mix18H he).trans (mix18_chain ha hq hd hb)
  rw [hv,mul_zero,zero_add] at hu
  rw [hw,mul_zero,zero_add] at hk
  obtain ⟨hl,hr⟩ := bin18_chord (p := p i) (Ioo_subset_Icc_self hb)
  have ht := mul_le_mul_of_nonneg_left hq' (sub_nonneg.mpr hb.2.le)
  rw [hk]
  constructor
  · linarith only [hu,hl,ht]
  intro heq
  exact ((hr.mp (le_antisymm hl (by linarith only [hu,ht,heq]))).resolve_left
    hb.1.ne').resolve_right hb.2.ne

theorem mix18_linear (hp : Law p) : gaussianWidth p ≤ bin18Lambda * mix18H p := by
  suffices ∀ k : ℕ, ∀ q : Fin n → ℝ, Law q → (positiveSupport q).card = k →
      gaussianWidth q ≤ bin18Lambda * mix18H q from this _ p hp rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro q hq he
    have hh := support_pos hq
    by_cases h : (positiveSupport q).card = 1
    · obtain ⟨hu,hv⟩ := mix18_vertex hq h
      rw [hu,hv,mul_zero]
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hh
    exact (mix18_step hq (by omega) (fun r hr hr' => ih _ (by rw [←he];exact hr') r hr rfl)
      hi).1

theorem mix18_half (hp : Law p) (h : 1 < (positiveSupport p).card)
    (he : gaussianWidth p = bin18Lambda * mix18H p) :
    ∀ i ∈ positiveSupport p, p i = 1/2 :=
  fun _ hi => (mix18_step hp h (fun _ hq _ => mix18_linear hq) hi).2 he

end Selection
