import Full18Formula
import Mathlib.Data.Set.Card

/-! The exact labeled solution set in the common low-order interval. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {a h ε : ℝ}

theorem full18_swap (n : ℕ) (a h : ℝ) (i j : Fin n) :
    full18Law n a h j = full18Law n a h i ∘ Equiv.swap i j := by
  let σ := Equiv.swap i j
  have hσ : σ j = i := Equiv.swap_apply_right i j
  funext k
  have he : σ k = i ↔ k = j := by rw [←hσ]; exact σ.injective.eq_iff
  change full18Law n a h j k = full18Law n a h i (σ k)
  simp only [full18Law,he]

theorem full18_injective (hn : 1 < n) (hh : (1:ℝ)/n < full18Head 1 (n-1) a h) :
    Function.Injective (full18Law n a h) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hl : (0:ℝ) < ↑(n-1 : ℕ) := Nat.cast_pos.mpr (by omega)
  intro i j he
  by_contra hij
  have heq := congrFun he i
  simp only [full18Law,hij,if_true,if_false] at heq
  rw [eq_div_iff hl.ne',Nat.cast_sub hn.le,Nat.cast_one] at heq
  linarith only [heq,(div_lt_iff₀ hn').mp hh]

theorem full18_explicit [NeZero n] (hn : 1 < n) (hε : 0 < ε) :
    ∃ b > (1:ℝ), ∀ a ∈ Ioo 1 b, ∀ h ∈ Ico ε (log n),
      (1:ℝ)/n < full18Head 1 (n-1) a h ∧ full18Head 1 (n-1) a h < 1 ∧
      (∀ p : Fin n → ℝ, Orbit11Opt false a h p ↔ TwoPattern p 1 (n-1) ∧
        Law p ∧ entropy a p = h) ∧
      {p : Fin n → ℝ | Orbit11Opt false a h p} = range (full18Law n a h) ∧
      {p : Fin n → ℝ | Orbit11Opt false a h p}.ncard = n := by
  obtain ⟨b,hb,h⟩ := full18_iff n hε
  refine ⟨b,hb,?_⟩
  intro a ha u hu
  obtain ⟨q,hq⟩ := orbit12_achieved (n := n) false ha.1
    (show u ∈ Icc 0 (log n) from ⟨hε.le.trans hu.1,hu.2.le⟩)
  obtain ⟨hl,hr,i,hi⟩ := full18_model ha.1 hq.1 hq.2.1 ((h a ha u hu q).mp hq).2.2 hn
  have hs : {p : Fin n → ℝ | Orbit11Opt false a u p} = range (full18Law n a u) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp',he,ht⟩ := (h a ha u hu p).mp hp
      obtain ⟨j,hj⟩ := (full18_model ha.1 hp' he ht hn).2.2
      exact ⟨j,hj.symm⟩
    rintro ⟨j,rfl⟩
    rw [full18_swap n a u i j,←hi]
    exact full18_permute hq _
  refine ⟨hl,hr,?_,hs,?_⟩
  · intro p
    rw [h a ha u hu p]
    tauto
  rw [hs,←image_univ,ncard_image_of_injective _ (full18_injective hn hl),ncard_univ,
    Nat.card_eq_fintype_card,Fintype.card_fin]

end Selection
