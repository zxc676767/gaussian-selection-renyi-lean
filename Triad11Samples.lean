import Triad11Cubic

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

theorem triad11_C_next : sharp10C 0.00033 ∈ Icc (0.413578587615409:ℝ) 0.413578587615410 := by
  have hc := (sharp10_integer (sharp10_Ri 1)).2.2
  rw [(sharp10_panel_values sharp10_point_003).2.2,show sharp10Right 1 = 0.00033 by
    norm_num [sharp10Right]] at hc
  have h := sharp10_read (l := 4135785876154097) (u := 4135785876154098) hc (by decide +kernel)
  push_cast at h
  have he := (abs_le.mp (sharp10_quad (y := 0.00033) (abs_le.mpr (by constructor <;> norm_num))).2.2)
  constructor <;> linarith only [h.1,h.2,he.1,he.2]

theorem triad11_B_initial : sharp10B 0 ∈ Icc (0.423142187660817:ℝ) 0.423142187660818 := by
  have hc := (sharp10_integer cert8_box_zero).2.1
  rw [(sharp10_panel_values sharp10_point_000).2.1] at hc
  have h := sharp10_read (l := 4231421876608172) (u := 4231421876608173) hc (by decide +kernel)
  push_cast at h
  have he := (abs_le.mp (sharp10_quad (y := 0) (by norm_num)).2.1)
  constructor <;> linarith only [h.1,h.2,he.1,he.2]

theorem triad11_interpolation (hf : ∀ t, DifferentiableAt ℝ sharp10E t) :
    ∃ a b : ℝ, 2*a ∈ Icc (-0.005980:ℝ) (-0.005978) ∧
      6*b ∈ Icc (-0.123:ℝ) (-0.118) ∧
      (∃ t ∈ Ioo (0:ℝ) 0.0003, sharp10E t = 2*a+6*b*t) ∧
      (∃ t ∈ Ioo (0:ℝ) 0.00033, deriv sharp10E t = 6*b) := by
  obtain ⟨a,b,h1,h2,h3,h4⟩ := triad11_hermite
    (h := 0.0003) (k := 0.00033) (by norm_num) (by norm_num)
    (F := sharp10C) (D := sharp10D) (E := sharp10E) (G := deriv sharp10E)
    (fun t => (sharp10C_diff t).hasDerivAt) (fun t => (sharp10D_diff t).hasDerivAt)
    (fun t => (hf t).hasDerivAt)
  obtain ⟨c0,c1⟩ := sharp10_C_origin
  obtain ⟨d0,d1⟩ := sharp10_D_origin
  obtain ⟨p0,p1⟩ := sharp10_C_sample
  obtain ⟨q0,q1⟩ := triad11_C_next
  refine ⟨a,b,?_,?_,h3,h4⟩ <;> constructor <;>
    linarith only [c0,c1,d0,d1,p0,p1,q0,q1,h1,h2]

end Selection
