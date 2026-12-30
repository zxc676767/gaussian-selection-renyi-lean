import Sharp9Tangent
import TriadThreshold

/-! A rational enclosure sufficient for strict positivity of the
second derivative after cancelling the linear term. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


theorem sharp9_enclosures :
    1/(2*π*√3) ∈ Icc (0.0918:ℝ) 0.0919 ∧
    3/(4*√π) ∈ Icc (0.423:ℝ) 0.4232 ∧
    9/(4*π*√3) ∈ Icc (0.413:ℝ) 0.414 ∧
    1-(triadOrder-1) ∈ Icc (0.7698:ℝ) 0.76981 := by
  have h1 : 1.732 ≤ √(3:ℝ) := by
    nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg (3:ℝ)]
  have h2 : √(3:ℝ) ≤ 1.7321 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h3 : 1.7724 ≤ √π := by nlinarith only [sq_sqrt pi_pos.le,sqrt_nonneg π,pi_gt_d4]
  have h4 : √π ≤ 1.7725 := by nlinarith only [sq_sqrt pi_pos.le,pi_lt_d4]
  have h5 := mul_le_mul pi_gt_d4.le h1 (by norm_num) pi_pos.le
  have h6 := mul_le_mul pi_lt_d4.le h2 (sqrt_nonneg _) (by norm_num)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [h6]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h5]
  · rw [le_div_iff₀ (by positivity)]
    linarith only [h4]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h3]
  · rw [le_div_iff₀ (by positivity)]
    linarith only [h6]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h5]
  · linarith only [triad_interval.2]
  · linarith only [triad_interval.1]

def sharp9Tune (g B C D : ℝ) := 3*(2*g-1)*C-D/B

theorem sharp9_tuning {g A B C I K : ℝ}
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
    0.04 < κ ∧ κ < 0.16 ∧
    D/3+(1-2*g)*B*C+κ*B/3 = 0 ∧
    0 < sharp9Curvature g κ B C D E := by
  intro D E κ
  have hp : 0 < B := by linarith only [hb.1]
  have hq : 0 < C := by linarith only [hc.1]
  have hd : 0.22 ≤ D ∧ D ≤ 0.265 := by
    unfold D
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hi.1,hi.2]
  have hu : 0.539 ≤ 2*g-1 := by linarith only [hg.1]
  have hv : 2*g-1 ≤ 0.54 := by linarith only [hg.2]
  have hl := mul_le_mul hu hc.1 (by norm_num) (by linarith only [hu])
  have hr := mul_le_mul hv hc.2 hq.le (by norm_num)
  have hm : κ*B = 3*(2*g-1)*B*C-D := by
    unfold κ sharp9Tune
    rw [sub_mul,div_mul_cancel₀ _ hp.ne']
    ring
  refine ⟨?_,?_,?_,?_⟩
  · have h : D/B < 0.6265 := by
      rw [div_lt_iff₀ hp]
      linarith only [hd.2,hb.1]
    unfold κ sharp9Tune
    linarith only [h,hl]
  · have h : 0.515 < D/B := by
      rw [lt_div_iff₀ hp]
      linarith only [hd.1,hb.2]
    unfold κ sharp9Tune
    linarith only [h,hr]
  · rw [hm]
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

end Selection
