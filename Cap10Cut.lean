import Cap10Closed
import Cap10Weight

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem cap10_cut {x : ℝ} {p : ℝ → ℝ} (h : Cap10Law x p) :
    {t | cap10Free p t} = univ ∨
      ∃ a : ℝ, a < cap10M x p ∧ {t | cap10Free p t} = Ioi a := by
  let S := {t | 0 < p t}
  by_cases hs : BddBelow S
  · right
    letI := h.prob
    have hl := pg9_L.integral h.offset h.mono h.nn h.bdd
    let m := cap10M x p
    have hz : (∫ u, millsL u-m ∂osc9Measure x p) = 0 := by
      rw [integral_sub hl (integrable_const m),cap10_convert x h.mono h.nn millsL]
      simp [m,cap10M]
    have ht : ∀ᶠ u in atTop, 0 < millsL u-m := by
      filter_upwards [eventually_ge_atTop m] with u hu
      exact sub_pos.mpr (hu.trans_lt (lt_add_of_pos_right _ (gaussianOmega_pos u)))
    obtain ⟨r,hr,hr'⟩ := (osc9_domain x h.mono).exists_neg
      (pg9_L.1.sub continuous_const) (hl.sub (integrable_const m)) hz ht
    have hm : sInf S < m := (csInf_le hs (show r ∈ S from hr)).trans_lt
      ((lt_add_of_pos_right _ (gaussianOmega_pos r)).trans (sub_neg.mp hr'))
    refine ⟨sInf S,hm,?_⟩
    ext t
    constructor
    · rintro ⟨u,hu,he⟩
      exact (csInf_le hs (show u ∈ S from he)).trans_lt hu
    intro hh
    obtain ⟨u,hu,hu'⟩ := exists_lt_of_csInf_lt (show S.Nonempty from ⟨r,hr⟩) (mem_Ioi.mp hh)
    exact ⟨u,hu',hu⟩
  left
  apply eq_univ_of_forall
  intro t
  obtain ⟨u,hu,hv⟩ := not_bddBelow_iff.mp hs t
  exact ⟨u,hv,hu⟩

end Selection
