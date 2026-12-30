import Quad10Tail
import Quad10Form
import Arc10Int

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem quad10_dom {f : ℝ → ℝ} (h : Quad10Fit f) {x t : ℝ} (hx : 0 ≤ x)
    (ht : 12 ≤ |t|) : |arc10W x t * f t| ≤ quad10Major t := by
  have hw : arc10W x t ≤ gaussianPDFReal 0 1 t := by
    rw [← gaussianPhi_mul_omega,mul_comm]
    exact mul_le_mul_of_nonneg_left (gaussianPhi_mono (sub_le_self t hx)) (gaussianOmega_pos _).le
  rw [abs_mul,abs_of_pos (arc10_W x t)]
  obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd⟩ := h
  have hh := quad10_near (by linarith : 1 ≤ 2*|t|) (by linarith : |t| ≤ 2*|t|-1) ha hb hc hd
  apply (mul_le_mul hw hh (abs_nonneg _) (gaussianPDFReal_nonneg _ _ _)).trans
  unfold quad10Major
  linarith only [mul_nonneg (gaussianPDFReal_nonneg 0 1 t) (pow_nonneg (abs_nonneg t) 3)]

theorem quad10_int {f : ℝ → ℝ} (h : Quad10Fit f) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun t => arc10W x t*f t) := by
  simpa only [indicator_univ] using arc10_integrable hx MeasurableSet.univ h.pg

theorem quad10_major_int : Integrable quad10Major := by
  unfold quad10Major
  apply Integrable.const_mul
  rw [← clip10_base]
  exact cap10_int cap10_normal.offset cap10_normal.mono cap10_normal.nn cap10_normal.bdd
    (Pg9.arg.abs.pow 3)

end Selection
