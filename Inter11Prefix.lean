import Inter11Regular
import NonregularPrefix

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ}
  {p q x y Λ β S U : ℝ}

theorem inter11_top_defect (hS : 0 < S) (hU : 0 < U)
    (hleft : Λ*exp (β*p)*U < 1) :
    0 ≤ S*exp (β*(-p))/U - Λ*S := by
  rw [sub_nonneg, le_div_iff₀ hU, mul_neg]
  have hh := mul_le_mul_of_nonneg_left hleft.le (mul_pos hS (exp_pos (-(β*p)))).le
  rw [mul_one, show S * exp (-(β*p)) * (Λ*exp (β*p)*U) =
      Λ*S*U*(exp (-(β*p))*exp (β*p)) by ring, ← exp_add,neg_add_cancel,exp_zero,mul_one] at hh
  exact hh

theorem PriceSolution.inter11_prefix (hs : PriceSolution α h u c) (ha : 1 < α)
    (hx : 0 < x) (hy : 0 < y) (hp0 : 9/8*x ≤ p)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q)
    (hx' : (α-1)*x = Λ*(exp ((α-1)*p)-1))
    (hy' : (α-1)*y = Λ*(1-exp (-((α-1)*q))))
    (hD : 1 < Λ*gaussianM u c x) :
    0.57*(y/x) ≤ q ∨ (p ≤ 0.57 ∧
      (Λ*gaussianM u c x-1)/chordR ((α-1)*p) ≤
        gaussianM u c x*exp ((α-1)*(-p))/gaussianM u c 0 - Λ*gaussianM u c x) := by
  let M := gaussianM u c
  let S := M x
  let a := backMap u c x
  let f := scoreCurve u c (α-1) x a
  have hp : 0 < p := by linarith only [hp0,hx]
  have hq : 0 < q := (sub_pos.mpr ((backMap_strict hs.law c)
    (lt_add_of_pos_right x hy))).trans_eq hr
  have hS : 0 < S := gaussianM_pos hs.law c x
  have ha0 : a (-p) = 0 := backMap_at hs.law c x _ _ (by
    rw [hl,neg_add_cancel,logGap_zero _ (gaussianJ_pos hs.law c _)])
  have ha1 : a 0 = x := backMap_at hs.law c x _ _ (by rw [zero_add])
  have h0 : f 0 = 1 := by
    change S * exp ((α-1)*0)/M (a 0) = 1
    rw [ha1,mul_zero,exp_zero,mul_one]
    exact div_self hS.ne'
  have hsub : Icc (-p) 0 ⊆ Icc (-p) q := Icc_subset_Icc_right hq.le
  have hd (t : ℝ) (ht : t ∈ Icc (-p) 0) := scoreCurve_back hs.law c (α-1) x a t
    (backMap_deriv hs.law c hx hy hl hr t (hsub ht))
  have hpre := nonreg_prefix (sub_pos.mpr ha) hp hq hx hy hS hD hx' hy' ha0 ha1
    (fun t ht => (hd t ht).1) h0 (fun t ht => (hd t ht).2.continuousAt.continuousWithinAt)
    (hs.inter11_regular_front hx hy hl hr hp0)
  have hh : scoreCurve u c (α-1) x a (-p) = S*exp ((α-1)*(-p))/M 0 := by
    change S * exp ((α-1)*(-p))/M (a (-p)) = _
    rw [ha0]
  rw [hh] at hpre
  exact hpre

theorem inter11_slope (hu : Law u) (hx : 0 < x) (hy : 0 < y)
    (hl : logGap (gaussianJ u c) x = p) (hq : y*gaussianM u c x ≤ q) :
    p*(y/x) ≤ q := by
  have ht := (edge_trap hu hx hl (fun t _ => gaussianM_second_reg8 hu c t)).2.1
  rw [← mul_div_assoc,div_le_iff₀ hx]
  linarith only [mul_le_mul_of_nonneg_right ht hy.le,mul_le_mul_of_nonneg_right hq hx.le]

end Selection
