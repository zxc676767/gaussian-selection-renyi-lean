import Sharp9Powers
import Sharp9Match
import Reg8Third

/-! The third and fourth derivatives at a homogeneous three-way tie.
No higher derivatives of the product kernel are needed. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

open ProbabilityTheory

def sharp9P := gaussianJ (nearUniform 3) 0
def sharp9D (t : ℝ) := 3 * (gaussianPhi t)^2 * gaussianPDFReal 0 1 t

theorem sharp9_P0 : sharp9P 0 = 1/3 :=
  triad_score_origin (nearUniform_pos (by decide : 0 < 3))

theorem sharp9_triad : nearUniform 3 = triadLaw := by
  funext i
  norm_num [nearUniform,triadLaw]

theorem sharp9_P1 : deriv sharp9P 0 = 3/(4*√π) := by
  rw [sharp9P,sharp9_triad,triadJ_first.deriv]

theorem sharp9_P2 : deriv (deriv sharp9P) 0 = 9/(4*π*√3) := by
  rw [sharp9P,sharp9_triad,triadJ_second.deriv]

theorem sharp9_derivative : deriv sharp9P = momentZoneJ sharp9D := by
  ext y
  have h := nearUniform_law (by decide : 0 < 3)
  rw [sharp9P,gaussianJ_deriv_sum h 0 y,momentZoneJ]
  apply integral_congr_ae
  filter_upwards with t
  have hs : positiveSupport (nearUniform 3) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun i => mem_positiveSupport.mpr (nearUniform_pos (by decide) i))
  rw [sharp9_sum (by decide : 0 < 3),sharp9D,← gaussianPhi_mul_omega]
  simp only [gaussianK,hs,Pi.zero_apply,sub_zero,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin]
  ring

theorem sharp9D_kernel : MomentZoneKernel sharp9D := by
  have h1 : Continuous gaussianPhi :=
    continuous_iff_continuousAt.mpr fun t => (gaussianPhi_deriv t).continuousAt
  have h2 : Continuous (gaussianPDFReal 0 1) :=
    continuous_iff_continuousAt.mpr fun t => (standardPDF_deriv t).continuousAt
  refine ⟨((continuous_const.mul (h1.pow 2)).mul h2).measurable,
    fun t => mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (gaussianPhi_pos t)))
      (gaussianPDFReal_pos _ _ _ one_ne_zero),?_⟩
  intro y
  have h : 0 < deriv sharp9P y := gaussianJ_deriv_pos (nearUniform_law (by decide)) 0 y
  rw [sharp9_derivative] at h
  exact Integrable.of_integral_ne_zero h.ne'

theorem sharp9_P3 : deriv (deriv (deriv sharp9P)) 0 =
    6*(∫ x, sharp9W x) - (3/(4*√π))/2 := by
  rw [sharp9_derivative,(momentZone_second sharp9D_kernel 0).2.deriv]
  have h (x : ℝ) : sharp9D x * (gaussianOmega (x-0) * millsQ (x-0)) =
      3*(sharp9B 2 x-sharp9B 0 x+3*sharp9A 1 x+2*sharp9W x) := by
    unfold sharp9D millsQ millsV millsL sharp9W sharp9A sharp9B
    rw [sub_zero,← gaussianPhi_mul_omega]
    ring
  simp_rw [h]
  have ha := (sharp9B_integrable 2).sub' (sharp9B_integrable 0)
  have hb := (sharp9A_integrable 1).const_mul 3
  rw [integral_mul_left,integral_add (ha.add'' hb) (sharp9W_integrable.const_mul 2),
    integral_add ha hb,integral_sub (sharp9B_integrable 2) (sharp9B_integrable 0),
    integral_mul_left,integral_mul_left,sharp9_b_rec 0,sharp9_a1,sharp9_b0]
  ring

theorem sharp9_P4 : HasDerivAt (deriv (deriv (deriv sharp9P)))
    (9*(∫ x, sharp9K x) - (15/2)*(∫ x, sharp9A 0 x)) 0 := by
  rw [sharp9_derivative]
  convert (reg8_third sharp9D_kernel 0).2 using 1
  have h (x : ℝ) : sharp9D x * (gaussianOmega (x-0) * reg8R (x-0)) =
      3*(sharp9B 3 x-3*sharp9B 1 x+7*sharp9A 2 x-4*sharp9A 0 x+
        12*sharp9X x+6*sharp9K x) := by
    unfold sharp9D reg8R millsQ millsV millsL sharp9K sharp9X sharp9W sharp9A sharp9B
    rw [sub_zero,← gaussianPhi_mul_omega]
    ring
  simp_rw [h]
  have ha := (sharp9B_integrable 1).const_mul 3
  have hb := (sharp9B_integrable 3).sub' ha
  have hc := (sharp9A_integrable 2).const_mul 7
  have hd := (sharp9A_integrable 0).const_mul 4
  have he := sharp9X_integrable.const_mul 12
  rw [integral_mul_left,integral_add (((hb.add'' hc).sub' hd).add'' he) (sharp9K_integrable.const_mul 6),
    integral_add ((hb.add'' hc).sub' hd) he,integral_sub (hb.add'' hc) hd,integral_add hb hc,
    integral_sub (sharp9B_integrable 3) ha,integral_mul_left,integral_mul_left,
    integral_mul_left,integral_mul_left,integral_mul_left,sharp9_b_rec 1,
    sharp9_a2,sharp9_b1,sharp9_x]
  ring

end Selection
