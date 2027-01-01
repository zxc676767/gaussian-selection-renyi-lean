import Run18GroupCost

/-! A uniform modulus for the Gaussian profile on the open unit
interval, independent of the locations of both masses. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


variable {b x t : ℝ}

theorem group18_nonneg (u : ℝ) : 0 ≤ clip10U u := by
  rw [← bin18_stop_value]
  exact integral_nonneg fun _ => le_max_right _ _

theorem group18_support (hb : b ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    bin18G b ≤ b*u + clip10U u := by
  obtain ⟨z,rfl⟩ := bin18_inverse hb
  exact (mix18_tangent z u).1

theorem group18_truncate (hx : x ∈ Ioo (0:ℝ) 1) (ht : 0 ≤ t) :
    ∃ u : ℝ, |u| ≤ t ∧ x*u + clip10U u ≤ bin18G x + clip10U t := by
  obtain ⟨z,hz⟩ := bin18_contact hx
  rw [← hz]
  rcases le_or_gt |z| t with h|h
  · exact ⟨z,h,le_add_of_nonneg_right (group18_nonneg t)⟩
  rcases lt_abs.mp h with h₁|h₂
  · exact ⟨t,(abs_of_nonneg ht).le,add_le_add
      ((mul_le_mul_of_nonneg_left h₁.le hx.1.le).trans
        (le_add_of_nonneg_right (group18_nonneg z))) le_rfl⟩
  refine ⟨-t,by rw [abs_neg,abs_of_nonneg ht],?_⟩
  rw [barrier18_reflect t]
  have hr := barrier18_reflect (-z)
  rw [neg_neg] at hr
  have hu := mul_nonneg (sub_nonneg.mpr hx.2.le) (sub_nonneg.mpr h₂.le)
  linarith only [hr,hu,group18_nonneg (-z)]

theorem group18_difference (hb : b ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1)
    (ht : 0 ≤ t) : bin18G b - bin18G x ≤ |b-x| * t + clip10U t := by
  obtain ⟨u,hu,hv⟩ := group18_truncate hx ht
  have hd : (b-x)*u ≤ |b-x| * t := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  linarith only [hd,hv,group18_support hb u]

end Selection
