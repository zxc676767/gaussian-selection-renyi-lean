import Run18MixTangent
import Run18BarrierTail

/-! Global secant estimates comparing the normal profile to a specified
reference probability. The moving mass need not stay away from zero. -/
noncomputable section
open Real Set
namespace Selection

variable {b r : ℝ}

theorem value18_contact (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ z, bin18G b = b*z + clip10U z ∧
      ∀ q ∈ Ioo (0:ℝ) 1, bin18G q ≤ q*z + clip10U z := by
  obtain ⟨t,rfl⟩ := bin18_inverse hb
  refine ⟨-t,(mix18_tangent _ _).2.mpr rfl,?_⟩
  intro q hq
  obtain ⟨u,rfl⟩ := bin18_inverse hq
  exact (mix18_tangent _ _).1

theorem value18_chord (hb : b ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo (0:ℝ) 1) (h : b ≤ r) :
    -(r-b)*(bin18G r/r) ≤ bin18G b-bin18G r ∧
    bin18G b-bin18G r ≤ (r-b)*(bin18G r/(1-r)) := by
  have hn := sub_nonneg.mpr h
  obtain ⟨z,hz,ht⟩ := value18_contact hb
  obtain ⟨v,hv,hu⟩ := value18_contact hr
  constructor
  · rw [←mul_div_assoc,div_le_iff₀ hr.1]
    linarith only [congrArg (fun w => r*w) hz,
      mul_le_mul_of_nonneg_left (ht r hr) hb.1.le,mul_nonneg hn (clip10_u_pos z).le]
  have he := clip10_u_pos (-v)
  rw [barrier18_reflect] at he
  have hh := he.le
  rw [←mul_div_assoc,le_div_iff₀ (sub_pos.mpr hr.2)]
  linarith only [congrArg (fun w => (1-b)*w) hv,
    mul_le_mul_of_nonneg_left (hu b hb) (sub_nonneg.mpr hr.2.le),mul_nonneg hn hh]

end Selection
