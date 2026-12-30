import ScoreDeriv
import Mathlib.Tactic.FieldSimp

/-! The second derivative of the actual common score on a uniform
three-label face. A shift by one controls the differentiated density
by the same integrable majorant as in the first variation. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def triadLaw : Fin 3 → ℝ := fun _ => 1/3

theorem triadLaw_prob : Law triadLaw := by
  constructor
  · intro i; norm_num [triadLaw]
  norm_num [triadLaw, Finset.sum_const]

def triadG (y t : ℝ) :=
  3 * gaussianPhi (t+y)^2 * gaussianPDFReal 0 1 (t+y) * gaussianOmega t

def triadD (y t : ℝ) :=
  (6 * gaussianPhi (t+y) * (gaussianPDFReal 0 1 (t+y))^2 -
    3 * gaussianPhi (t+y)^2 * (t+y) * gaussianPDFReal 0 1 (t+y)) * gaussianOmega t

theorem triad_scoreDerivative (y : ℝ) : scoreDerivative triadLaw 0 y = triadG y := by
  have hu : positiveSupport triadLaw = Finset.univ := by
    ext j
    rw [mem_positiveSupport]
    norm_num [triadLaw]
  funext t
  simp [scoreDerivative, hu, Finset.prod_const, triadG, Finset.card_erase_of_mem]
  ring

theorem triadG_deriv (y t : ℝ) :
    HasDerivAt (fun v => triadG v t) (triadD y t) y := by
  have hi := (hasDerivAt_id' y).const_add t
  have hφ := (standardPDF_deriv (t+y)).comp y hi
  have hΦ := (gaussianPhi_deriv (t+y)).comp y hi
  convert ((((hΦ.pow 2).const_mul 3).mul hφ).mul_const (gaussianOmega t)) using 1
  unfold triadD
  simp only [Function.comp_apply, mul_one]
  ring

theorem triad_abs_pdf (x : ℝ) :
    |x| * gaussianPDFReal 0 1 x ≤
      exp (1/2) * (gaussianPDFReal 0 1 (x+1) + gaussianPDFReal 0 1 (x-1)) := by
  have h : |x| ≤ exp (-x) + exp x := by
    rw [abs_le]
    constructor <;> linarith [add_one_le_exp x,add_one_le_exp (-x),exp_pos x,exp_pos (-x)]
  apply (mul_le_mul_of_nonneg_right h (gaussianPDFReal_nonneg 0 1 x)).trans
  simp only [scoreNormal_identity]
  rw [add_mul, mul_add, mul_left_comm (exp (-x)), mul_left_comm (exp x),
    mul_left_comm (exp (1/2)), mul_left_comm (exp (1/2)), ← exp_add, ← exp_add,
    ← exp_add, ← exp_add]
  exact le_of_eq (by ring_nf)


theorem triadD_bound {v : ℝ} (t : ℝ) (hv : v ∈ Metric.ball 0 1) :
    ‖triadD v t‖ ≤ (6 * scoreNormalConst + 6 * exp (1/2)) * scoreMajorant 2 t := by
  let z := t+v
  let f := gaussianPDFReal 0 1 z
  let g := gaussianPhi z
  let o := gaussianOmega t
  have hf : 0 ≤ f := gaussianPDFReal_nonneg _ _ _
  have hg : 0 ≤ g := (gaussianPhi_pos z).le
  have hgle : g ≤ 1 := gaussianPhi_le_one z
  have ho : 0 ≤ o := (scoreOmega_pos t).le
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hv
  have h1 : f * o ≤ scoreMajorant 2 t := scoreMajorant_bound 2 v t (by linarith)
  have h2 : |z| * f * o ≤ exp (1/2) * (scoreMajorant 2 t + scoreMajorant 2 t) := by
    refine (mul_le_mul_of_nonneg_right (triad_abs_pdf z) ho).trans ?_
    rw [mul_assoc, add_mul, show z+1 = t+(v+1) by dsimp [z]; ring,
      show z-1 = t+(v-1) by dsimp [z]; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add (scoreMajorant_bound _ _ _ (by linarith))
      (scoreMajorant_bound _ _ _ (by linarith))) (exp_pos _).le
  have h3 := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left hf hgle).trans (scoreNormal_le z)) (mul_nonneg hf ho)
  have h4 := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (abs_nonneg z) hf) ho)
    (show g^2 ≤ 1 by nlinarith)
  rw [Real.norm_eq_abs]
  change |(6*g*f^2 - 3*g^2*z*f) * o| ≤ _
  rw [sub_mul]
  apply le_trans (abs_sub _ _)
  rw [abs_of_nonneg (by positivity : 0 ≤ 6*g*f^2*o),
    abs_mul, abs_mul, abs_mul, abs_of_nonneg hf, abs_of_nonneg ho, abs_of_nonneg (by positivity : 0 ≤ 3*g^2)]
  linarith [mul_le_mul_of_nonneg_left h1 scoreNormalConst_pos.le]


end Selection
