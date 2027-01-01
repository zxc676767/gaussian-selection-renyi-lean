import Run18RareCurve

noncomputable section
open Real Set
namespace Selection

theorem rare18_middle : StrictAntiOn rare18Gap (Icc 1 rare18S) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun t _ => (rare18_gap_d t).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Icc] at ht
  rw [(rare18_gap_d t).deriv]
  exact (rare18_slope_right ht.1.le rare18_s.1.le ht.2).trans_eq rare18_stationary.2

theorem rare18_separate {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    min (rare18Gap 0) (rare18Gap 1) ≤ rare18Gap x := by
  have hc : ContinuousOn rare18Gap Set.univ :=
    fun t _ => (rare18_gap_d t).continuousAt.continuousWithinAt
  rcases le_total 0 (rare18Slope x) with h|h
  · have hm : MonotoneOn rare18Gap (Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hc.mono (subset_univ _)) (fun t _ => (rare18_gap_d t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [interior_Icc] at ht
      rw [(rare18_gap_d t).deriv]
      exact h.trans (rare18_slope_left.antitoneOn
        ⟨ht.1.le,ht.2.le.trans hu⟩ ⟨hx,hu⟩ ht.2.le)
    exact (min_le_left _ _).trans (hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx)
  have hm : AntitoneOn rare18Gap (Icc x 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.mono (subset_univ _)) (fun t _ => (rare18_gap_d t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(rare18_gap_d t).deriv]
    exact (rare18_slope_left.antitoneOn ⟨hx,hu⟩
      ⟨hx.trans ht.1.le,ht.2.le⟩ ht.1.le).trans h
  exact (min_le_right _ _).trans (hm (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu)

theorem rare18_gap {y : ℝ} (hy : y < rare18S) :
    ∃ e > (0:ℝ), ∀ x ∈ Icc 0 y, e ≤ rare18Gap x := by
  let z := max 1 y
  have hz : z < rare18S := max_lt rare18_s.1 hy
  have h := le_max_left (1:ℝ) y
  have hp : 0 < rare18Gap z := rare18_stationary.1.symm.trans_lt
    (rare18_middle ⟨h,hz.le⟩ ⟨rare18_s.1.le,le_rfl⟩ hz)
  refine ⟨min (rare18Gap 0) (rare18Gap z),lt_min rare18_origin hp,?_⟩
  intro x hx
  rcases le_total x 1 with hl|hl
  · have hm := rare18_middle.antitoneOn (left_mem_Icc.mpr rare18_s.1.le) ⟨h,hz.le⟩ h
    exact (min_le_min le_rfl hm).trans (rare18_separate hx.1 hl)
  have ht : x ≤ z := hx.2.trans (le_max_right _ _)
  exact (min_le_right _ _).trans
    (rare18_middle.antitoneOn ⟨hl,ht.trans hz.le⟩ ⟨h,hz.le⟩ ht)

end Selection
