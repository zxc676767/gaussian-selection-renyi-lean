import Var9Positive
import Osc9Test
import Osc9Support
import MillsVariable

/-! The centered first Mills moment is antitone, just like every hinge.
Subtracting the hinge at the mean score makes the product nonnegative
everywhere. A common strict witness lies below both the hinge and the mean. -/
noncomputable section
open MeasureTheory Set Filter
namespace Selection

theorem act9_cov_sign {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ} (hp : Monotone p)
    (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t) [IsProbabilityMeasure (osc9Measure x p)]
    {m : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m) (t : ℝ) :
    (0 ≤ ∫ u, (m-millsL u)*var9H x t u ∂osc9Measure x p) ∧
      ((∃ v < t, 0 < p v) → 0 < ∫ u, (m-millsL u)*var9H x t u ∂osc9Measure x p) := by
  have hd := osc9_domain x hp
  have hL := pg9_L.integral hx hp hn hb
  have hz : (∫ u, millsL u-m ∂osc9Measure x p) = 0 := by
    rw [integral_sub hL (integrable_const m),he]
    simp
  have ht : ∀ᶠ u in atTop, 0 < millsL u-m := by
    filter_upwards [eventually_ge_atTop m] with u hu
    exact sub_pos.mpr (hu.trans_lt (lt_add_of_pos_right _ (gaussianOmega_pos u)))
  obtain ⟨r,hr,hr'⟩ := hd.exists_neg (pg9_L.1.sub continuous_const)
    (hL.sub (integrable_const m)) hz ht
  have hm := (millsL_pos r).trans (sub_neg.mp hr')
  let a := millsX m
  have ha : millsL a = m := millsL_x hm
  let f := fun u => m-millsL u
  let B := var9H x t
  have hf : Pg9 f := (Pg9.cn m).sub pg9_L
  have hB : Pg9 B := var9_major x t
  have hanti : Antitone B := by
    intro u v huv
    exact max_le_max (sub_le_sub_left ((osc9_zmono x).monotone huv) _) le_rfl
  let F := fun u => f u * (B u-B a)
  have hF : Pg9 F := hf.mul (hB.sub (Pg9.cn (B a)))
  have hpos (u : ℝ) : 0 ≤ F u := by
    rcases le_total u a with hu|hu
    · exact mul_nonneg (sub_nonneg.mpr ((millsL_strict.monotone hu).trans_eq ha))
        (sub_nonneg.mpr (hanti hu))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha.symm.trans_le (millsL_strict.monotone hu)))
      (sub_nonpos.mpr (hanti hu))
  have hf0 : (∫ u, f u ∂osc9Measure x p) = 0 := by
    unfold f
    rw [integral_sub (integrable_const m) hL,he]
    simp
  have hcent : (∫ u, F u ∂osc9Measure x p) =
      ∫ u, (m-millsL u)*var9H x t u ∂osc9Measure x p := by
    unfold F
    simp only [mul_sub]
    rw [integral_sub ((hf.mul hB).integral hx hp hn hb)
      ((hf.integral hx hp hn hb).mul_const (B a)),integral_mul_right,hf0,zero_mul,sub_zero]
  rw [← hcent]
  refine ⟨integral_nonneg hpos,?_⟩
  rintro ⟨v,hv,hv'⟩
  let w := min v r
  have hw : 0 < p w := by
    unfold w
    rcases le_total v r with h|h
    · rw [min_eq_left h]; exact hv'
    rw [min_eq_right h]; exact hr
  have hwt : w < t := lt_of_le_of_lt (min_le_left _ _) hv
  have hl : millsL w < m := (millsL_strict.monotone (min_le_right _ _)).trans_lt (sub_neg.mp hr')
  have hwa : w < a := millsL_strict.lt_iff_lt.mp (hl.trans_eq ha.symm)
  have hgt : B a < B w := by
    have hd' : 0 < osc9Z x t-osc9Z x w := sub_pos.mpr (osc9_zmono x hwt)
    unfold B var9H
    rw [max_eq_left hd'.le]
    exact max_lt (sub_lt_sub_left (osc9_zmono x hwa) _) hd'
  exact hd.pos hF.1 (hF.integral hx hp hn hb) (fun u _ => hpos u) hw
    (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hgt))

theorem act9_cov {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ} (hp : Monotone p)
    (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t) [IsProbabilityMeasure (osc9Measure x p)]
    {m : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m) (t : ℝ) :
    0 ≤ ∫ u, (m-millsL u)*var9H x t u ∂osc9Measure x p :=
  (act9_cov_sign hx hp hb hn he t).1

theorem act9_mix_cov {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ} (hp : Monotone p)
    (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t) [IsProbabilityMeasure (osc9Measure x p)]
    {m : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hv : ∀ᵐ t ∂ν, ∃ u < t, 0 < p u) :
    0 < ∫ u, (m-millsL u)*var9Avg x ν u ∂osc9Measure x p := by
  have hf := (Pg9.cn m).sub pg9_L
  exact var9_positive_mix hf.1 ((hf.mul (pg9_Z x)).integral hx hp hn hb)
    (hv.mono fun t ht => (act9_cov_sign hx hp hb hn he t).2 ht)

end Selection
