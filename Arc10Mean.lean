import Arc10Int
import Arc10Mix

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def arc10Score (h t : ℝ) := millsL t-h

theorem arc10_score_pg (h : ℝ) : Pg9 (arc10Score h) := pg9_L.sub (Pg9.cn h)

theorem arc10_lift {d x : ℝ} (hd : 0 ≤ d) (hx : d ≤ x) {h : ℝ} (hh : 0 < h)
    {S : Set ℝ} (hs : MeasurableSet S)
    (hi : 0 < arc10I d S (arc10Score h)) : 0 < arc10I x S (arc10Score h) := by
  rcases hx.eq_or_lt with rfl|hx
  · exact hi
  let a := millsX h
  have ha : millsL a = h := millsL_x hh
  apply lt_of_lt_of_le (mul_pos (arc10_pos x d a) hi)
  unfold arc10I
  rw [← integral_mul_left]
  apply integral_mono ((arc10_integrable hd hs (arc10_score_pg h)).const_mul _)
    (arc10_integrable (hd.trans hx.le) hs (arc10_score_pg h))
  intro t
  by_cases ht : t ∈ S
  · simp only [indicator_of_mem ht]
    have hw : arc10Ratio x d t * arc10W d t = arc10W x t := by
      unfold arc10Ratio arc10W
      rw [mul_left_comm,div_mul_cancel₀ _ (gaussianPhi_pos _).ne']
    rw [← hw,mul_assoc]
    rcases le_total a t with h1|h1
    · exact mul_le_mul_of_nonneg_right ((show Monotone (arc10Ratio x d) from
        (arc10_mono hx).monotone) h1) (mul_nonneg (arc10_W d t).le
        (sub_nonneg.mpr (ha.ge.trans (millsL_strict.monotone h1))))
    exact mul_le_mul_of_nonpos_right ((arc10_mono hx).monotone h1)
      (mul_nonpos_of_nonneg_of_nonpos (arc10_W d t).le
        (sub_nonpos.mpr ((millsL_strict.monotone h1).trans_eq ha)))
  simp [ht]

theorem arc10_witness {x C : ℝ} {S : Set ℝ} (h : Cap10Law x (slide10Ray S C)) :
    ∃ r ∈ S, millsL r < cap10M x (slide10Ray S C) := by
  let p := slide10Ray S C
  letI := h.prob
  have hl := pg9_L.integral h.offset h.mono h.nn h.bdd
  let m := cap10M x p
  have hz : (∫ u, millsL u-m ∂osc9Measure x p) = 0 := by
    rw [integral_sub hl (integrable_const m),cap10_convert x h.mono h.nn millsL]
    simp [m,p,cap10M]
  have ht : ∀ᶠ u in atTop, 0 < millsL u-m := by
    filter_upwards [eventually_ge_atTop m] with u hu
    exact sub_pos.mpr (hu.trans_lt (lt_add_of_pos_right _ (gaussianOmega_pos u)))
  obtain ⟨r,hr,hr'⟩ := (osc9_domain x h.mono).exists_neg
    (pg9_L.1.sub continuous_const) (hl.sub (integrable_const m)) hz ht
  refine ⟨r,?_,sub_neg.mp hr'⟩
  by_contra hn
  have he : 0 < slide10Ray S C r := hr
  simp [slide10Ray,hn] at he

end Selection
