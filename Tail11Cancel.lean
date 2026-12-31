import Tail11First

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open Profiles
variable {p q x y β S V Λ A B d r : ℝ}

theorem tail11_middle (hx : 0 < x) (hp0 : 9/8*x ≤ p) (hb : 0 < β)
    (hL : 0 < Λ) (hS : 0 < S) (hh : S*x ≤ p+x^2/3)
    (hx' : β*x = Λ*(exp (β*p)-1)) : Λ*S-1 ≤ 0.30*x := by
  have ht : Λ*p ≤ x := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [hx',mul_le_mul_of_nonneg_left (add_one_le_exp (β*p)) hL.le]
  apply le_of_mul_le_mul_right _ (show 0 < p by linarith only [hx,hp0])
  linarith only [mul_le_mul_of_nonneg_left hp0 hx.le,hh,
    mul_le_mul_of_nonneg_left ht hS.le,sq_nonneg x]

theorem tail11_cancel (hr : 0 < r) (hb : 0 < β) (hu : β ≤ 0.25)
    (hp : 0 < p) (hd : 0 < d) (hpr : p*r ≤ q)
    (hB : 0 ≤ B)
    (hchoice : 0.57*r ≤ q ∨ (p ≤ 0.57 ∧ d/chordR (β*p) ≤ B))
    (hsecond : exp ((1-β)*q)*A + r^2*exp (-((1-β)*p))*B ≤ (1+r)^2*d) :
    exp ((1-β)*q)*A ≤ (1+r*(2+1.76*q))*d := by
  have hh : 0 < q := (mul_pos hp hr).trans_le hpr
  rcases hchoice with H|⟨_,H⟩
  · have hrq : r ≤ 1.76*q := by linarith only [H,hh]
    have h0 := mul_nonneg (mul_nonneg (sq_nonneg r) (exp_pos (-((1-β)*p))).le) hB
    linarith only [hsecond,h0,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrq hr.le) hd.le]
  have ht := nonreg_left_small hb (by linarith only [hu]) hp hd H
  have hg : p*r ≤ 1.76*q := by linarith only [hpr,hh]
  linarith only [hsecond,mul_le_mul_of_nonneg_left ht (sq_nonneg r),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg hr.le) hd.le]

theorem tail11_bottom (hz : 0 < β*q) (hV : 0 < V) (hS : 0 < S) (hD : 1 < Λ*S)
    (hy' : β*y = Λ*(1-exp (-(β*q)))) (hE : 1.03*(β*y*V) ≤ exp (β*q)-1) :
    0.03 < S*exp (β*q)/V - Λ*S := by
  have ht : Λ*(exp (β*q)-1) = β*y*exp (β*q) := by
    rw [hy',mul_assoc,sub_mul,one_mul,←exp_add,neg_add_cancel,exp_zero]
  have h1 : 1.03*(Λ*V) ≤ exp (β*q) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr (one_lt_exp_iff.mpr hz))
    linarith only [congrArg (·*V) ht,mul_le_mul_of_nonneg_right hE (exp_pos (β*q)).le]
  rw [lt_sub_iff_add_lt,lt_div_iff₀ hV]
  linarith only [mul_le_mul_of_nonneg_left h1 hS.le,mul_lt_mul_of_pos_right hD hV]

end Selection
