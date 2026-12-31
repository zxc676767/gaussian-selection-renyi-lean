import Cone11Secant
import Tail11Cancel

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open Profiles
variable {p q x y β S V Λ A B d r : ℝ}

theorem cone11_bottom (hz : 0 < β*q) (hV : 0 < V) (hS : 0 < S) (hD : 1 < Λ*S)
    (hy' : β*y = Λ*(1-exp (-(β*q)))) (hE : 1.05*(β*y*V) ≤ exp (β*q)-1) :
    0.05 < S*exp (β*q)/V - Λ*S := by
  have ht : Λ*(exp (β*q)-1) = β*y*exp (β*q) := by
    rw [hy',mul_assoc,sub_mul,one_mul,←exp_add,neg_add_cancel,exp_zero]
  have h1 : 1.05*(Λ*V) ≤ exp (β*q) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr (one_lt_exp_iff.mpr hz))
    linarith only [congrArg (·*V) ht,mul_le_mul_of_nonneg_right hE (exp_pos (β*q)).le]
  rw [lt_sub_iff_add_lt,lt_div_iff₀ hV]
  linarith only [mul_le_mul_of_nonneg_left h1 hS.le,mul_lt_mul_of_pos_right hD hV]


theorem cone11_cancel (h4 : 4 ≤ y) (hy : y ≤ 4.44) (hx : 0 < x) (hx' : x ≤ 0.125)
    (hq : 7.7 ≤ q) (hq' : q ≤ 9) (hb : 0 < β) (hu : β ≤ 0.25)
    (hp : 0 < p) (hd : 0 < d) (hd' : d ≤ 0.30*x) (hpr : p*(y/x) ≤ q) (hA : 0.05 < A)
    (hchoice : 0.57*(y/x) ≤ q ∨ (p ≤ 0.57 ∧ d/chordR (β*p) ≤ B))
    (hsecond : exp ((1-β)*q)*A + (y/x)^2*exp (-((1-β)*p))*B ≤ (1+y/x)^2*d) : False := by
  have hq0 : 0 < q := by linarith only [hq]
  have hy0 : 0 < y := by linarith only [h4]
  have hr : 0 < y/x := div_pos hy0 hx
  have hbig : q < 0.57*(y/x) := by
    rw [← mul_div_assoc,lt_div_iff₀ hx]
    linarith only [h4,mul_le_mul hq' hx' hx.le (by norm_num)]
  have ht := nonreg_left_small hb (by linarith only [hu]) hp hd (hchoice.resolve_left hbig.not_le).2
  have hm : exp ((1-β)*q)*A ≤ (1+(y/x)*(2+q))*d := by
    linarith only [hsecond,mul_le_mul_of_nonneg_left ht (sq_nonneg (y/x)),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpr hr.le) hd.le]
  have hl : 320 ≤ exp ((1-β)*q) := by
    refine le_trans ?_ (exp_le_exp.mpr
      (show 3*q/4 ≤ (1-β)*q by linarith only [mul_le_mul_of_nonneg_right hu hq0.le]))
    linarith only [cone11_rise hq,hq]
  have hh := hm.trans (mul_le_mul_of_nonneg_left hd' (by positivity))
  have hid : (1+y/x*(2+q))*(0.30*x) = 0.30*(x+y*(2+q)) := by
    field_simp
    ring
  rw [hid] at hh
  linarith only [hh,hx',mul_le_mul hy (add_le_add_right hq' 2) (by positivity) (by norm_num),
    mul_le_mul hl hA.le (by norm_num) (exp_pos _).le]

end Selection
