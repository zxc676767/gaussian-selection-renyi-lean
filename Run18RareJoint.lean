import Run18MixJoint
import Run18MixTangent
import Run18MixFace

/-! A single Gaussian coordinate against an independent, possibly
shifted and non-Gaussian alternative. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set
namespace Selection

variable {n : ℕ} {b : ℝ}

theorem rare18_joint (i : Fin n) {Y : (Fin n → ℝ) → ℝ}
    (hm : Measurable Y) (hy : Integrable Y (gaussianSpace n))
    (hi : IndepFun (fun x => x i) Y (gaussianSpace n))
    (hb : b ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    bin18G b - b*((∫ x, Y x ∂gaussianSpace n)+t) ≤
      ∫ x, max (x i-Y x-t) 0 ∂gaussianSpace n := by
  have hx := (canonical_scores n).1 i
  have he := mix18_joint (measurable_pi_apply i) hm hi
    (f := fun v => max (v.1-v.2-t) 0) (by fun_prop)
  have hh := mix18_int hx hy t
  rw [he,integral_prod_symm _ hh]
  have hg : Integrable (fun x => bin18G b - b*(Y x+t)) (gaussianSpace n) :=
    (integrable_const _).sub ((hy.add (integrable_const _)).const_mul _)
  have hl : bin18G b - b*((∫ x, Y x ∂gaussianSpace n)+t) =
      ∫ x, bin18G b - b*(Y x+t) ∂gaussianSpace n := by
    have hz : Integrable (fun x => b*(Y x+t)) (gaussianSpace n) :=
      (hy.add (integrable_const t)).const_mul b
    rw [integral_sub (integrable_const (bin18G b)) hz,
       show (∫ x, b*(Y x+t) ∂gaussianSpace n) =
          b*(∫ x, Y x+t ∂gaussianSpace n) from integral_smul b (fun x => Y x+t),
       integral_add hy (integrable_const t)]
    simp
  rw [hl]
  apply integral_mono hg hh.integral_prod_right
  intro y
  obtain ⟨v,rfl⟩ := bin18_inverse hb
  have hc := (mix18_tangent v (Y y+t)).1
  have hd : (∫ x, max (x i-(Y y+t)) 0 ∂gaussianSpace n) = clip10U (Y y+t) := by
    rw [←bin18_stop_value,←canonical_map n i,integral_map (measurable_pi_apply i).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [sub_add_eq_sub_sub] at hd
  exact le_trans (sub_le_iff_le_add'.mpr hc) hd.ge

end Selection
