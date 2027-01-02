import Run18PhaseCellGlue
import Run18PhaseArcResult

/-! A smooth representative of the phase on a closed cell with no interior zeros. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

theorem phasecell18_extend (hab : a < b) (hf : ∀ t ∈ Icc a b, AnalyticAt ℝ F t)
    (hn : ∀ t ∈ Ioo a b, F t ≠ 0) :
    ∃ T : ℝ → ℝ, (∀ t ∈ Icc a b, ContDiffAt ℝ 1 T t) ∧
      (∀ t ∈ Ioo a b, T =ᶠ[𝓝 t] phasearc18Theta F) ∧
      T a = phasearc18Start F a ∧ T b = phasearc18End F b := by
  have hl : ¬ ∀ᶠ t in 𝓝 a, F t = 0 := by
    intro h
    obtain ⟨t,ht,he⟩ := ((show ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b from Ioo_mem_nhdsGT hab).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
    exact hn t ht he
  have hr : ¬ ∀ᶠ t in 𝓝 b, F t = 0 := by
    intro h
    obtain ⟨t,ht,he⟩ := ((show ∀ᶠ t in 𝓝[<] b, t ∈ Ioo a b from Ioo_mem_nhdsLT hab).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
    exact hn t ht he
  obtain ⟨_,L,_,hdL,_,heL,_,hvL⟩ := phasearc18_result (hf a (left_mem_Icc.mpr hab.le)) hl
  obtain ⟨R,_,hdR,_,heR,_,hvR,_⟩ := phasearc18_result (hf b (right_mem_Icc.mpr hab.le)) hr
  have el := phasecell18_left hab heL R
  have er := phasecell18_right hab heR L
  refine ⟨phasecell18Patch a b L (phasearc18Theta F) R,?_,
    fun _ ht => phasecell18_mid ht _ _ _,el.eq_of_nhds.trans hvL,er.eq_of_nhds.trans hvR⟩
  rintro t ⟨ht,ht'⟩
  rcases ht.eq_or_lt with rfl|ht
  · exact hdL.congr_of_eventuallyEq el
  rcases ht'.eq_or_lt with rfl|ht'
  · exact hdR.congr_of_eventuallyEq er
  exact (phasearc18_smooth (hf t ⟨ht.le,ht'.le⟩) (hn t ⟨ht,ht'⟩)).congr_of_eventuallyEq
    (phasecell18_mid ⟨ht,ht'⟩ _ _ _)

end Selection
