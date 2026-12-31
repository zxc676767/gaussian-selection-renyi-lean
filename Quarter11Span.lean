import Quarter11Chain
import ZoneRatio

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection
open SharpGap

def Quarter11Span (x y : ℤ) :=
  ∀ t ∈ Icc (-3:ℝ) 3, slide11Value x ≤ t → t ≤ slide11Value y →
  ∃ s ρ : ℝ, t ≤ s ∧ -0.083*t ≤ ρ * (1-0.083*t^2/2) ∧
    ∀ m Q, 0 < m → Quarter11Dom s m Q → quarter11Target ρ m < Q

theorem Quarter11Span.join {x y z : ℤ} (h : Quarter11Span x y) (h' : Quarter11Span y z) :
    Quarter11Span x z := by
  intro t ht h₁ h₂
  rcases le_total t (slide11Value y) with he|he
  · exact h _ ht h₁ he
  exact h' _ ht he h₂

theorem quarter11_shift_bound {x t ρ : ℝ} (hx : -3 ≤ x) (ht : t ∈ Icc (-3:ℝ) 3) (hxt : x ≤ t)
    (hρ : -0.083*x ≤ ρ*(1-0.083*x^2/2)) : -0.083*t ≤ ρ*(1-0.083*t^2/2) := by
  have hp : 0 < 1-0.083*x^2/2 := tilt_weight_pos (by norm_num) (by norm_num) ⟨hx,hxt.trans ht.2⟩
  have hq : 0 < 1-0.083*t^2/2 := tilt_weight_pos (by norm_num) (by norm_num) ht
  have he : -9 ≤ x*t := by
    rcases le_total x 0 with hx'|hx'
    · linarith only [mul_le_mul_of_nonpos_left ht.2 hx',hx]
    linarith only [mul_le_mul_of_nonneg_left ht.1 hx',hxt,ht.2]
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_right hρ hq.le,
    mul_nonneg (sub_nonneg.mpr hxt) (show 0 ≤ 1+0.083*x*t/2 by linarith only [he])]

theorem Quarter11Step.span {x y : ℤ} (h : Quarter11Step x y) : Quarter11Span x y := by
  obtain ⟨hx,ρ,hr,h⟩ := h
  exact fun _ ht hxt hty => ⟨_,ρ,hty,quarter11_shift_bound hx ht hxt hr,h⟩

end Selection
