import Sharp10Cubic
import Sharp10Calibration

/-! The same 0.0003 sample, combined with a two-sided Taylor estimate
for the second derivative, controls the fourth derivative at zero. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


theorem sharp10_E_origin : sharp10E 0 ∈ Icc (-0.0069:ℝ) (-0.005) := by
  have h1 (t : ℝ) : HasDerivAt sharp10C (sharp10D t) t :=
    (sharp10C_diff t).hasDerivAt
  have h2 (t : ℝ) : HasDerivAt sharp10D (sharp10E t) t :=
    (sharp10D_diff t).hasDerivAt
  have h3 (t : ℝ) (ht : |t| ≤ 0.01) : |sharp10E t-sharp10E 0| ≤ 9*|t| :=
    sharp10E_move (by linarith only [ht])
  have h4 (t : ℝ) (ht : |t| ≤ 0.01) : |-sharp10E t- -sharp10E 0| ≤ 9*|t| := by
    rw [neg_sub_neg,abs_sub_comm]
    exact h3 t ht
  have hx : |(0.0003:ℝ)| ≤ 0.01 := abs_le.mpr (by constructor <;> norm_num)
  have hu := sharp10_remainder h1 h2 h3 hx
  have hl := sharp10_remainder (f := fun t => -sharp10C t) (d := fun t => -sharp10D t)
    (q := fun t => -sharp10E t) (fun t => (h1 t).neg) (fun t => (h2 t).neg) h4 hx
  rw [abs_of_pos (by norm_num : (0:ℝ) < 0.0003)] at hu hl
  constructor
  · linarith only [hl,sharp10_C_sample.1,sharp10_C_origin.2,sharp10_D_origin.2]
  linarith only [hu,sharp10_C_sample.2,sharp10_C_origin.1,sharp10_D_origin.1]

theorem sharp10_V_origin : 0.006 < sharp10V 0 := by
  have hb : 0.423 ≤ sharp10B 0 := sharp9_enclosures.2.1.1.trans_eq sharp9_P1.symm
  have hc : 0.41349 ≤ sharp10C 0 := by linarith only [sharp10_C_origin.1]
  have hd : 0.24823 ≤ sharp10D 0 := by linarith only [sharp10_D_origin.1]
  have he : -0.0069 ≤ sharp10E 0 := sharp10_E_origin.1
  have hk : 0.08273 ≤ sharp9Kappa := by linarith only [sharp10_calibration.1]
  have hs : 0.423^2 ≤ (sharp10B 0)^2 := by nlinarith only [hb]
  have ht : (sharp10C 0)^2 ≤ 0.4135^2 := by nlinarith only [hc,sharp10_C_origin.2]
  have h1 := mul_le_mul (show 0.46038 ≤ 2-2*sharp10g by linarith only [sharp10_g.2])
    (mul_le_mul hb hd (by norm_num) (sharp10B_pos _).le) (by norm_num)
    (by linarith only [sharp10_g.2])
  have h2 := mul_le_mul (show 2*sharp10g-1 ≤ 0.53962 by linarith only [sharp10_g.2])
    ht (sq_nonneg _) (by norm_num)
  have h3 := mul_le_mul hk (show 2.7698*0.423^2+(1/3)*0.41349 ≤
      (2+sharp10g)*(sharp10B 0)^2 + (1/3)*sharp10C 0 by
    linarith only [mul_le_mul (show 2.7698 ≤ 2+sharp10g by linarith only [sharp10_g.1])
      hs (by norm_num) (by linarith only [sharp10_g.1]),hc])
    (by norm_num) (by linarith only [hk])
  rw [sharp10V,sharp10Form,sharp9_P0]
  linarith only [h1,h2,h3,he]

end Selection
