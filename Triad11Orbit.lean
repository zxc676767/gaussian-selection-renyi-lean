import Triad11Transport

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open ProbabilityTheory MeasureTheory

def triad11Avg (a b c : ℝ) (F : Triad11Vec → ℝ) : ℝ :=
  (F ![a,b,c]+F ![b,c,a]+F ![c,a,b])/3

def triad11Scale (a b c : ℝ) := exp (-(a^2+b^2+c^2)/2)
def triad11Lin (a b c : ℝ) (x : Triad11Vec) := a*x 0+b*x 1+c*x 2
def triad11Sum (x : Triad11Vec) := x 0+x 1+x 2

def triad11Excess (a b c : ℝ) (x : Triad11Vec) :=
  triad11Scale a b c * ((exp (triad11Lin a b c x) + exp (triad11Lin b c a x) +
    exp (triad11Lin c a b x))/3-1)

variable {a b c : ℝ}

theorem triad11_excess_nonneg (h : a+b+c = 0) (x : Triad11Vec) :
    0 ≤ triad11Excess a b c x := by
  apply mul_nonneg (exp_pos _).le
  have hz : triad11Lin a b c x + triad11Lin b c a x + triad11Lin c a b x = 0 := by
    unfold triad11Lin
    linarith only [congrArg (fun z => z*(x 0+x 1+x 2)) h]
  linarith only [hz,add_one_le_exp (triad11Lin a b c x),add_one_le_exp (triad11Lin b c a x),
    add_one_le_exp (triad11Lin c a b x)]

theorem triad11_pdf_shift (x t : ℝ) :
    gaussianPDFReal 0 1 (x-t) = exp (x*t-t^2/2)*gaussianPDFReal 0 1 x := by
  rw [strong_pdf_id,strong_pdf_id,mul_left_comm,← exp_add]
  congr 2
  ring

theorem triad11_shift_factor (h : a+b+c = 0) (x : Triad11Vec) (s : ℝ) :
    triad11Density (x+triad11Shift ![a,b,c] s) =
    triad11Scale a b c * exp (triad11Lin a b c x) * triad11Density (x+triad11Shift 0 s) := by
  simp only [triad11Density,Fin.prod_univ_three,triad11Shift,Pi.add_apply,Pi.zero_apply,sub_zero,
    show ![a,b,c] 0 = a from rfl,show ![a,b,c] 1 = b from rfl,
    show ![a,b,c] 2 = c from rfl,← add_sub_assoc]
  rw [triad11_pdf_shift,triad11_pdf_shift,triad11_pdf_shift]
  have he : exp ((x 0+s)*a-a^2/2)*exp ((x 1+s)*b-b^2/2)*exp ((x 2+s)*c-c^2/2) =
      triad11Scale a b c * exp (triad11Lin a b c x) := by
    unfold triad11Scale triad11Lin
    rw [← exp_add,← exp_add,← exp_add]
    congr 1
    linarith only [congrArg (fun z => z*s) h]
  rw [← he]
  ring

theorem triad11_average_factor (h : a+b+c = 0) (x : Triad11Vec) (s : ℝ) :
    triad11Avg a b c (fun v => triad11Density (x+triad11Shift v s)) -
      triad11Scale a b c * triad11Density (x+triad11Shift 0 s) =
      triad11Excess a b c x * triad11Density (x+triad11Shift 0 s) := by
  dsimp only [triad11Avg,triad11Excess]
  rw [triad11_shift_factor h,triad11_shift_factor (show b+c+a = 0 by linarith only [h]),
    triad11_shift_factor (show c+a+b = 0 by linarith only [h]),
    show triad11Scale b c a = triad11Scale a b c by unfold triad11Scale;congr 1;ring,
    show triad11Scale c a b = triad11Scale a b c by unfold triad11Scale;congr 1;ring]
  ring

theorem triad11_shift_zero (x : Triad11Vec) (s : ℝ) :
    exp (3*s^2/2)*triad11Density (x+triad11Shift 0 s) =
      exp (-triad11Sum x*s)*triad11Density x := by
  simp only [triad11Density,Fin.prod_univ_three,triad11Shift,Pi.add_apply,Pi.zero_apply,sub_zero]
  have hi (r) : gaussianPDFReal 0 1 (r+s) =
      exp (r*(-s)-(-s)^2/2)*gaussianPDFReal 0 1 r := by
    simpa only [sub_neg_eq_add] using triad11_pdf_shift r (-s)
  rw [hi,hi,hi]
  have he : exp (3*s^2/2)*exp (x 0*(-s)-(-s)^2/2)*exp (x 1*(-s)-(-s)^2/2)*
      exp (x 2*(-s)-(-s)^2/2) = exp (-triad11Sum x*s) := by
    unfold triad11Sum
    rw [← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  rw [← he]
  ring

end Selection
