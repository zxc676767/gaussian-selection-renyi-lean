import ZoneLines

/-! Homogeneous quartic lower bounds for the terminal test. -/
noncomputable section
namespace Selection

theorem last_poly_left {x : ℝ} (h : 2 ≤ 4*x) (h' : 4*x ≤ 5) :
    0 < zoneTail (3.5-x) ((310+284*x)/(300+80*x)) := by
  have hu := sub_nonneg.mpr h
  have hv := sub_nonneg.mpr h'
  have hd : (0:ℝ) < (300+80*x) := by linarith
  have he : (3:ℝ)^4 * 3200000 * (300+80*x)^2 * zoneTail (3.5-x) ((310+284*x)/(300+80*x)) =
      (3:ℝ)^4 +
      4609240831 * (4*x-2)^0 * (5-4*x)^4 +
      33467030524 * (4*x-2)^1 * (5-4*x)^3 +
      82989710682 * (4*x-2)^2 * (5-4*x)^2 +
      85416765916 * (4*x-2)^3 * (5-4*x)^1 +
      30725069074 * (4*x-2)^4 * (5-4*x)^0 := by
    unfold zoneTail zoneWeight
    field_simp
    all_goals ring
  apply pos_of_mul_pos_right _ (by positivity : (0:ℝ) ≤ (3:ℝ)^4 * 3200000 * (300+80*x)^2)
  rw [he]
  positivity

theorem last_poly_right {x : ℝ} (h : 5 ≤ 4*x) (h' : 4*x ≤ 26) :
    0 < zoneTail (3.5-x) ((310+284*x)/400) := by
  have hu := sub_nonneg.mpr h
  have hv := sub_nonneg.mpr h'
  have hd : (0:ℝ) < 400 := by linarith
  have he : (21:ℝ)^4 * 3200000 * 400^2 * zoneTail (3.5-x) ((310+284*x)/400) =
      (21:ℝ)^4 +
      30725069074 * (4*x-5)^0 * (26-4*x)^4 +
      1029821888956 * (4*x-5)^1 * (26-4*x)^3 +
      5055439649946 * (4*x-5)^2 * (26-4*x)^2 +
      7072750865404 * (4*x-5)^3 * (26-4*x)^1 +
      964475372287 * (4*x-5)^4 * (26-4*x)^0 := by
    unfold zoneTail zoneWeight
    field_simp
    all_goals ring
  apply pos_of_mul_pos_right _ (by positivity : (0:ℝ) ≤ (21:ℝ)^4 * 3200000 * 400^2)
  rw [he]
  positivity

end Selection
