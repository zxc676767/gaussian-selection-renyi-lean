import Seed18Price
import Seed18Tail

/-! A quantitative dual comparison with the active binary face. -/
noncomputable section
open Real MeasureTheory
namespace Selection

variable {r : Fin 3 → Fin 3} {c : Fin 3 → ℝ} {v t u : ℝ}

theorem seed18_surplus (hr : Active seed18P r) (c : Fin 3 → ℝ)
    (hv : 0 < v) (ht : v*t = u) :
    faceB (gaussianSpace 3) (fun i x => x i) id (seed18Shift c t) ≤
      faceB (gaussianSpace 3) (fun i x => x i) r c +
      exp (-u)*(∫ x, seed18Error v x ∂gaussianSpace 3) := by
  have hi := (canonical_scores 3).1
  have hg := seed18_error_integrable v
  unfold faceB surplus
  rw [←integral_mul_left,←integral_add (faceB_int hi r c) (hg.const_mul _)]
  apply integral_mono (faceB_int hi id (seed18Shift c t)) ((faceB_int hi r c).add (hg.const_mul _))
  intro x
  have h₀ := le_topValue (fun i => x (r i) + c (r i)) 0
  have h₁ := le_topValue (fun i => x (r i) + c (r i)) 1
  rw [hr.2 0 seed18_active0] at h₀
  rw [hr.2 1 seed18_active1] at h₁
  have hpos := mul_nonneg (exp_pos (-u)).le (seed18_error_nonneg hv x)
  apply topValue_le
  intro i
  fin_cases i
  · change x 0 + c 0 ≤ _
    exact le_add_of_le_of_nonneg h₀ hpos
  · change x 1 + c 1 ≤ _
    exact le_add_of_le_of_nonneg h₁ hpos
  change x 2 + (c 1 - t) ≤ topValue (fun i => x (r i) + c (r i)) + exp (-u)*seed18Error v x
  linarith only [h₁,seed18_error_point hv ht x]

theorem seed18_compare (hu : 16 ≤ u) (hr : Active seed18P r)
    (hc : gaussianWidth seed18P = gaussianFaceCost r seed18P c)
    (hv : 0 < v) (ht : v*t = u) :
    gaussianWidth (seed18Q u) - gaussianWidth seed18P ≤
      exp (-u)*((∫ x, seed18Error v x ∂gaussianSpace 3) - (u/8*(c 0-c 1)-t)) := by
  have h := width_le_cost (canonical_scores 3).1 (canonical_scores 3).2.1
    (seed18_lawQ hu) (seed18Shift c t)
  change gaussianWidth (seed18Q u) ≤ gaussianFaceCost id (seed18Q u) (seed18Shift c t) at h
  rw [hc]
  unfold gaussianFaceCost cost at h ⊢
  rw [seed18_shift_price] at h
  linarith only [h,seed18_surplus hr c hv ht]

theorem seed18_improve : ∃ u, 16 ≤ u ∧ gaussianWidth (seed18Q u) < gaussianWidth seed18P := by
  obtain ⟨r,c,hr,hc,he⟩ := seed18_prices
  let D := c 0 - c 1
  have hd : 0 < D := sub_pos.mpr hc
  let v := 16/D
  have hv : 0 < v := by unfold v; positivity
  let A := ∫ x, seed18Error v x ∂gaussianSpace 3
  let u := max 16 (16*A/D + 1)
  have hu : 16 ≤ u := le_max_left _ _
  have hA : A < D*u/16 := by
    have h : 16*A/D < u := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    rw [lt_div_iff₀ (by norm_num),mul_comm A,mul_comm D]
    exact (div_lt_iff₀ hd).mp h
  have ht : v*(D*u/16) = u := by
    unfold v
    field_simp
    ring
  refine ⟨u,hu,sub_neg.mp ((seed18_compare hu hr he hv ht).trans_lt ?_)⟩
  apply mul_neg_of_pos_of_neg (exp_pos _)
  change A - (u/8*D - D*u/16) < 0
  linarith only [hA]

end Selection
