import Sharp10Form

/-! An explicit positive lower bound for the second derivative at
the double zero. The coefficient calculation uses the square estimate
from Sharp9Bounds. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


theorem sharp10_at_zero {g A B C I K : ℝ}
    (ha : A ∈ Icc (0.0918:ℝ) 0.0919)
    (hb : B ∈ Icc (0.423:ℝ) 0.4232)
    (hc : C ∈ Icc (0.413:ℝ) 0.414)
    (hg : g ∈ Icc (0.7698:ℝ) 0.76981)
    (hi : 0.79*A ≤ I ∧ I ≤ (0.8+1/18)*A)
    (hk : 2.61*I - 1.358*A ≤ K)
    (h0 : C/3 = g*B^2) :
    let D := 6*I-B/2
    let E := 9*K-15/2*A
    let κ := sharp9Tune g B C D
    0.0027 < sharp9Curvature g κ B C D E := by
  intro D E κ
  have hp : 0 < B := by linarith only [hb.1]
  have hq : 0 < C := by linarith only [hc.1]
  have hd : 0.22 ≤ D ∧ D ≤ 0.265 := by
    unfold D
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hi.1,hi.2]
  have hu : 0.539 ≤ 2*g-1 := by linarith only [hg.1]
  have hm : κ*B = 3*(2*g-1)*B*C-D := by
    unfold κ sharp9Tune
    rw [sub_mul,div_mul_cancel₀ _ hp.ne']
    ring
  have hid : sharp9Curvature g κ B C D E = E/3 - 4*g*B*D +
      (2*g-1)*(C^2+6*B^2*C) := by
    unfold sharp9Curvature
    linear_combination (κ-6*(2*g-1)*C)*h0 + (2+2*g)*B*hm
  rw [hid]
  have hf : 4*g*B ≤ 1.305 := by
    linarith only [mul_le_mul hg.2 hb.2 hp.le (by norm_num)]
  have hf' := mul_le_mul_of_nonneg_right hf ((by norm_num : (0:ℝ) ≤ 0.22).trans hd.1)
  have hB : 0.1789 ≤ B^2 := by nlinarith only [hb.1]
  have hC : 0.413^2 + 6*0.1789*0.413 ≤ C^2 + 6*B^2*C := by
    linarith only [mul_le_mul hB hc.1 (by norm_num) (sq_nonneg B),
      mul_le_mul hc.1 hc.1 (by norm_num) hq.le]
  have hG := mul_le_mul hu hC (by norm_num) (by linarith only [hu])
  unfold D at hf'
  unfold D E
  linarith only [hf',hG,hk,ha.2,hb.1]

theorem sharp10V_lower : 0.0027 < sharp10V 0 := by
  obtain ⟨ha,hb,hc,hg⟩ := sharp9_enclosures
  rw [← sharp9_a0] at ha
  rw [sharp10V_zero]
  exact sharp10_at_zero ha hb hc hg sharp9_bounds sharp9_square sharp9_D0

end Selection
