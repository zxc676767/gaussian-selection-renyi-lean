import Arc10Mean

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem arc10_bound {d x h C : ℝ} (hd : 0 ≤ d) (hx : d ≤ x) (hh : 0 < h)
    {S T : Set ℝ} (hs : Slide10Ray S) (ht : MeasurableSet T) (hst : S ⊆ T)
    (hc : 0 < C) (hw : Cap10Law x (slide10Ray S C))
    (hi : 0 < arc10I d T (arc10Score h)) : h < cap10M x (slide10Ray S C) := by
  by_contra! hm
  obtain ⟨r,hr,hr'⟩ := arc10_witness hw
  have hu : MeasurableSet S := by
    rcases hs with rfl|⟨a,_,rfl⟩
    · exact MeasurableSet.univ
    exact measurableSet_Ioi
  have hf : ∀ t ∈ T, t ∉ S → arc10Score h t ≤ 0 := by
    intro t _ hn
    have he : t ≤ r := by
      by_contra! h
      apply hn
      rcases hs with h'|⟨a,_,h'⟩
      · rw [h']; exact mem_univ _
      rw [h'] at hr ⊢
      exact (mem_Ioi.mp hr).trans h
    exact sub_nonpos.mpr ((millsL_strict.monotone he).trans (hr'.le.trans hm))
  have hj := (arc10_lift hd hx hh ht hi).trans_le
    (arc10_cut hw.offset (arc10_score_pg h) ht hu hf (fun _ ht h => (h (hst ht)).elim))
  have hk := mul_pos hc hj
  rw [← arc10_scale] at hk
  letI := hw.prob
  have hj' := pg9_L.integral hw.offset hw.mono hw.nn hw.bdd
  unfold arc10Score at hk
  rw [← cap10_convert _ hw.mono hw.nn,integral_sub hj' (integrable_const _),
    cap10_convert _ hw.mono hw.nn] at hk
  simp at hk
  exact (not_lt_of_ge hm) hk

theorem arc10_box {x h C X V : ℝ} {S : Set ℝ} (hs : Slide10Ray S) (hc : 0 < C)
    (hw : Cap10Law x (slide10Ray S C)) (hm : cap10M x (slide10Ray S C) ≤ h)
    (hx : 0 ≤ X) (hi : 0 < arc10I X univ (arc10Score h))
    (hj : 0 < arc10I 0 (Ioi V) (arc10Score h)) :
    x < X ∧ Ioi V ⊆ S := by
  constructor
  · exact lt_of_not_ge fun hg => (not_lt_of_ge hm)
      (arc10_bound hx hg (hw.pos.trans_le hm) hs MeasurableSet.univ (subset_univ _) hc hw hi)
  intro t ht
  by_contra hn
  have hk : S ⊆ Ioi V := by
    intro r hr
    rcases hs with he|⟨a,_,he⟩
    · rw [he] at hn; exact (hn (mem_univ t)).elim
    rw [he] at hn hr
    exact (mem_Ioi.mp ht).trans ((le_of_not_gt (show ¬ a < t from hn)).trans_lt (mem_Ioi.mp hr))
  exact (not_lt_of_ge hm)
    (arc10_bound le_rfl hw.offset (hw.pos.trans_le hm) hs measurableSet_Ioi hk hc hw hj)

end Selection
