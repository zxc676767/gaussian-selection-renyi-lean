import Full10Normalize

/-! An equivalent statement in the original cutoff notation. At a
finite endpoint the closed and open versions agree almost everywhere. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {x C a : ℝ} {S : Set ℝ}

def Full10Theorem209 : Prop :=
  ∀ {x C : ℝ} {S : Set ℝ}, 0 ≤ x → Full10Ray S → 0 < C →
    (∫ t, full10Density x S C t) = 1 →
    (∫ t, full10Density x S C t * millsL t) ≤ 5 →
    Full10Conclusion (full10Density x S C)

theorem full10_coefficients (t : ℝ) :
    millsL t = -deriv gaussianOmega t / gaussianOmega t ∧
    millsQ t = deriv (deriv gaussianOmega) t / gaussianOmega t ∧
    wr9R t = -deriv (deriv (deriv gaussianOmega)) t / gaussianOmega t := by
  refine ⟨?_,?_,wr9_R_formula t⟩
  · rw [eq_div_iff (gaussianOmega_pos _).ne',(gaussianOmega_deriv t).deriv,millsL]
    ring
  rw [eq_div_iff (gaussianOmega_pos _).ne',(gaussianOmega_second t).deriv,mul_comm]

theorem full10_209 (ht : Slide10Test) : Full10Theorem209 := by
  intro x C S hx hs hc
  exact full10_upper ht hx hs.up hc

theorem full10_ae (x C a : ℝ) :
    full10Density x (Ici a) C =ᵐ[volume] osc9Density x (slide10Ray (Ioi a) C) := by
  rw [← full10_density]
  have h : ∀ᵐ t : ℝ, t ≠ a := by
    rw [ae_iff]
    simp
  filter_upwards [h] with t ht
  by_cases ha : a < t
  · simp only [full10Density,indicator_of_mem (show t ∈ Ici a from ha.le),
      indicator_of_mem (show t ∈ Ioi a from ha)]
  have hb := lt_of_le_of_ne (le_of_not_gt ha) ht
  simp [full10Density,ha,not_le.mpr hb]

theorem full10_test_iff : Slide10Test ↔ Full10Theorem209 := by
  refine ⟨full10_209,?_⟩
  intro ht x hx S hs C hc hm h5
  obtain ⟨U,hu,he⟩ : ∃ U, Full10Ray U ∧
      full10Density x U C =ᵐ[volume] osc9Density x (slide10Ray S C) := by
    rcases hs with rfl|⟨a,_,rfl⟩
    · exact ⟨univ,Or.inl rfl,ae_of_all _ (fun t => congrFun (full10_density x univ C) t)⟩
    exact ⟨Ici a,Or.inr ⟨a,rfl⟩,full10_ae _ _ _⟩
  have hi (g : ℝ → ℝ) :
      (∫ t, full10Density x U C t*g t) = cap10Int x (slide10Ray S C) g := by
    apply integral_congr_ae
    filter_upwards [he] with t h
    rw [h]
  have hl := ht hx.1 hu hc ((integral_congr_ae he).trans hm) ((hi millsL).trans_le h5)
  simp only [Full10Conclusion,hi] at hl
  exact hl.2

theorem full10_uniform_209 (ht : Slide10Test) :
    ∃ ε > (0:ℝ), ∀ {x C : ℝ} {S : Set ℝ}, 0 ≤ x → Full10Ray S → 0 < C →
      (∫ t, full10Density x S C t) = 1 →
      (∫ t, full10Density x S C t * millsL t) ≤ 5 →
      let m := ∫ t, full10Density x S C t * millsL t
      let Q := ∫ t, full10Density x S C t * millsQ t
      let R := ∫ t, full10Density x S C t * wr9R t
      R + m*Q - 2*Q^2/m ≤ -ε := by
  obtain ⟨ε,hε,hh⟩ := slide10_uniform_iff.mp ht
  refine ⟨ε,hε,?_⟩
  intro x C S hx hs hc hm h5
  rw [full10_density] at hm h5 ⊢
  exact hh _ _ (full10_law hs.up hc hx hm h5)

end Selection
