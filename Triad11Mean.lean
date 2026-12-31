import Triad11Power

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x y : ℝ} {F D E : ℝ → ℝ}

theorem triad11_negative (hx : 0 < x) (hy : 0 < y)
    (hd : ∀ z ∈ Icc (-x) y, HasDerivAt F (D z) z)
    (he : ∀ z ∈ Icc (-x) y, HasDerivAt D (E z) z)
    (h : x*F y + y*F (-x) ≤ (x+y)*F 0) :
    ∃ z ∈ Ioo (-x) y, E z ≤ 0 := by
  have hx' := neg_neg_of_pos hx
  have h1 : Icc (-x) 0 ⊆ Icc (-x) y := Icc_subset_Icc le_rfl hy.le
  have h2 : Icc 0 y ⊆ Icc (-x) y := Icc_subset_Icc hx'.le le_rfl
  obtain ⟨a,ha,ea⟩ := exists_hasDerivAt_eq_slope F D hx'
    (fun z hz => (hd z (h1 hz)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (h1 (Ioo_subset_Icc_self hz)))
  obtain ⟨b,hb,eb⟩ := exists_hasDerivAt_eq_slope F D hy
    (fun z hz => (hd z (h2 hz)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (h2 (Ioo_subset_Icc_self hz)))
  have h3 : Icc a b ⊆ Icc (-x) y := Icc_subset_Icc ha.1.le hb.2.le
  have hab := ha.2.trans hb.1
  obtain ⟨z,hz,ez⟩ := exists_hasDerivAt_eq_slope D E hab
    (fun z hz => (he z (h3 hz)).continuousAt.continuousWithinAt)
    (fun z hz => he z (h3 (Ioo_subset_Icc_self hz)))
  refine ⟨z,⟨ha.1.trans hz.1,hz.2.trans hb.2⟩,?_⟩
  rw [ez,ea,eb,sub_zero,zero_sub,neg_neg]
  apply div_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr hab.le)
  apply sub_nonpos.mpr
  rw [div_le_div_iff₀ hy hx]
  linarith only [h]

def triad11W (β Λ z : ℝ) := exp ((1-β)*triad11T β Λ z)

variable {β Λ z k c : ℝ}

theorem triad11_WD (hb : 0 < β) (hΛ : 0 < Λ) (hl : 0 < triad11L β Λ z) :
    HasDerivAt (triad11W β Λ) ((1-β)*triad11W β Λ z/(Λ*triad11L β Λ z)) z := by
  convert (((triad11_TD hb hΛ hl).const_mul (1-β)).exp) using 1
  unfold triad11W
  ring

def triad11WD (β Λ z : ℝ) := (1-β)*triad11W β Λ z/(Λ*triad11L β Λ z)

theorem triad11_WE (hb : 0 < β) (hΛ : 0 < Λ) (hl : 0 < triad11L β Λ z) :
    HasDerivAt (triad11WD β Λ) ((1-β)*triad11W β Λ z/(Λ*triad11L β Λ z)^2) z := by
  convert (((triad11_WD hb hΛ hl).const_mul (1-β)).div
    ((triad11_LD β Λ z).const_mul Λ) (mul_pos hΛ hl).ne') using 1
  field_simp
  ring

end Selection
