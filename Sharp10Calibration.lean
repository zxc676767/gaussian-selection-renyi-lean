import Sharp10Edge00

/-! The calibration and the first endpoint give explicit enclosures
for the slope and moments near the origin. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


theorem sharp10_read {a : Cert8Box} {l u : ℤ} (ha : Cert8In a x)
    (h : (cert8BoxRat l (10^16)).2 ≤ a.1 ∧ a.2 ≤ (cert8BoxRat u (10^16)).1) :
    (l:ℝ)/10^16 ≤ x ∧ x ≤ (u:ℝ)/10^16 := by
  have h1 := sharp10_order (cert8_box_rat l (10^16) (by norm_num)) ha h.1
  have h2 := sharp10_order ha (cert8_box_rat u (10^16) (by norm_num)) h.2
  push_cast at h1 h2
  rw [show (10:ℝ)^16 = 10000000000000000 by norm_num]
  exact ⟨h1,h2⟩

theorem sharp10_calibration : sharp9Kappa ∈ Icc (0.08273093896118:ℝ) 0.08273093896125 := by
  have hk := sharp10_Ki
  rw [sharp10_known_K] at hk
  have h := sharp10_read (l := 827309389611807) (u := 827309389612491) hk (by decide +kernel)
  push_cast at h
  constructor <;> linarith only [h.1,h.2,(abs_le.mp sharp10_tilt_err).1,(abs_le.mp sharp10_tilt_err).2]

theorem sharp10_D_origin : sharp10D 0 ∈ Icc (0.248231440472819:ℝ) 0.248231440472820 := by
  have hd := sharp10_Di
  rw [sharp10Di,(sharp10_panel_values sharp10_point_001).2.2,
    (sharp10_panel_values sharp10_point_000).2.2] at hd
  have h := sharp10_read (l := 2482314404728193) (u := 2482314404728194) hd (by decide +kernel)
  push_cast at h
  constructor <;> linarith only [h.1,h.2,(abs_le.mp sharp10_diff_err).1,(abs_le.mp sharp10_diff_err).2]

theorem sharp10_C_origin : sharp10C 0 ∈ Icc (0.413496671566343:ℝ) 0.413496671566345 := by
  have hc := (sharp10_integer cert8_box_zero).2.2
  rw [(sharp10_panel_values sharp10_point_000).2.2] at hc
  have h := sharp10_read (l := 4134966715663440) (u := 4134966715663441) hc (by decide +kernel)
  push_cast at h
  have he := (abs_le.mp (sharp10_quad (y := 0) (by norm_num)).2.2)
  constructor <;> linarith only [h.1,h.2,he.1,he.2]

theorem sharp10_C_sample : sharp10C 0.0003 ∈ Icc (0.413571140728878:ℝ) 0.413571140728879 := by
  have hc := (sharp10_integer (sharp10_Ri 0)).2.2
  rw [(sharp10_panel_values sharp10_point_002).2.2,show sharp10Right 0 = 0.0003 by
    norm_num [sharp10Right]] at hc
  have h := sharp10_read (l := 4135711407288787) (u := 4135711407288788) hc (by decide +kernel)
  push_cast at h
  have he := (abs_le.mp (sharp10_quad (y := 0.0003) (abs_le.mpr (by constructor <;> norm_num))).2.2)
  constructor <;> linarith only [h.1,h.2,he.1,he.2]

end Selection
