import Quad10Form
import Arc10Int
import RingPanel

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem quad10_box {a b : ℝ} (ha : -12 ≤ a) (hb : b ≤ 12) (hd : b-a ≤ 3/2) :
    PanelRange a b := by
  intro z hz
  obtain ⟨h1,h2⟩ := hz
  norm_num at h1 h2
  refine ⟨by linarith only [hd,h2],?_⟩
  intro y hy
  obtain ⟨hl,hr⟩ := abs_le.mp h1
  obtain ⟨hu,hv⟩ := abs_le.mp hy
  rw [abs_le]
  constructor <;> linarith only [hd,hl,hr,hu,hv,ha,hb]

theorem quad10_hol {f : ℝ → ℝ} (hf : Quad10Fit f)
    {a b : ℝ} (hp : PanelRange a b) (x : ℝ) :
    RingExtension a b (7/2) (10^6) (fun t => (arc10W x t*f t)/10^15) := by
  obtain ⟨A,B,C,D,rfl,hA,hB,hC,hD⟩ := hf
  refine ⟨fun z => stripOmega z * stripPhi (z-x) * quad10Form A B C D z/10^15,?_,?_⟩
  · intro z hz
    obtain ⟨hi,hr⟩ := hp z hz
    have hm : |z.im| ≤ 1.26 := by linarith
    have hw : |z.re| ≤ 25 := by simpa using hr 0 (by norm_num)
    have hl : ‖stripL z‖ ≤ 130 := (strip_ratio_bound hm).2.trans
      ((mul_le_mul_of_nonneg_left (strip_mills_bound (by norm_num) (abs_le.mp hw).2)
        (by norm_num : (0:ℝ) ≤ 5)).trans (by norm_num))
    have ho : ‖stripOmega z‖ ≤ 130 := (strip_ratio_bound hm).1.trans
      ((mul_le_mul_of_nonneg_left (strip_omega_bound (by norm_num) (abs_le.mp hw).1)
        (by norm_num : (0:ℝ) ≤ 5)).trans (by norm_num))
    have hq := quad10_form_bound (by norm_num) hl ho hA hB hC hD
    have hg : ‖stripPhi (z-x)‖ ≤ 100 := by
      have he : (z-x).im = z.im := by simp
      have hw' := stripPhi_bound (z-x) (by rw [he]; exact hi.le)
      rw [he] at hw'
      exact hw'.trans ((exp_le_exp.mpr (by nlinarith : z.im^2/2 ≤ 2*z.im^2)).trans
        (zone_panel_exp hi))
    refine ⟨((((strip_ratio_diff hm).1.mul
      ((stripPhi_diff _).comp z (differentiableAt_id.sub_const (x:ℂ)))).mul
        (quad10_diff A B C D hm)).div_const _),?_⟩
    rw [norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_ofNat]
    have hv := mul_le_mul (mul_le_mul ho hg (norm_nonneg _) (by norm_num))
      hq (norm_nonneg _) (by norm_num)
    linarith only [hv]
  intro t _
  dsimp only
  rw [strip_omega_real,← Complex.ofReal_sub,stripPhi_real,quad10_real,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,show (10:ℂ)^15 = ↑((10:ℝ)^15) by norm_num,← Complex.ofReal_div,
    Complex.ofReal_re]
  rfl

end Selection
