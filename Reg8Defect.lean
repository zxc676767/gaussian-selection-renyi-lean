import Reg8Face

/-! Exact rescaling of the second-variation inequality. Both
linear terms disappear under this rescaling. -/
noncomputable section
open Real
namespace Selection

variable {β p q r S U V m Λ y : ℝ}

theorem reg8_rescale (hb : 0 < β) (hy : 0 < y)
    (hU : 0 < U) (hS : 0 < S) (hV : 0 < V) (hm : 1 ≤ m) (hΛ : 0 < Λ)
    (hD : 1 < Λ*S) (htop : Λ*exp (β*p)*U ≤ 1)
    (he : β*y = Λ*(1-exp (-(β*q))))
    (ht : exp ((1-β)*q)*(S*exp (β*q)/V-Λ*S) +
      r^2*exp (-((1-β)*p))*(S*exp (β*(-p))/U-Λ*S) ≤ (1+r)^2*(Λ*S-1)/m) :
    exp ((1-β)*q)*S*(exp (β*q)-1-β*y*V) ≤
      V*(1+r)^2*(β*y*S-1+exp (-(β*q))) := by
  have hB : 0 ≤ S*exp (β*(-p))/U-Λ*S := by
    rw [sub_nonneg,le_div_iff₀ hU,mul_neg,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left htop hS.le]
  have hr := mul_nonneg (mul_nonneg (sq_nonneg r) (exp_pos (-((1-β)*p))).le) hB
  have hdiv : (1+r)^2*(Λ*S-1)/m ≤ (1+r)^2*(Λ*S-1) := by
    simpa only [div_one] using div_le_div_of_nonneg_left
      (mul_nonneg (sq_nonneg (1+r)) (sub_nonneg.mpr hD.le)) zero_lt_one hm
  have ha := (le_add_of_nonneg_right hr).trans (ht.trans hdiv)
  have hex : β*y*exp (β*q) = Λ*(exp (β*q)-1) := by
    rw [he,mul_assoc,sub_mul,one_mul,← exp_add,neg_add_cancel,exp_zero]
  have h1 : β*y*V*(S*exp (β*q)/V-Λ*S) = Λ*S*(exp (β*q)-1-β*y*V) := by
    rw [mul_sub,mul_assoc, mul_div_cancel₀ _ hV.ne']
    linarith only [congrArg (fun z => S*z) hex]
  have h2 : β*y*S*(Λ*S-1) = Λ*S*(β*y*S-1+exp (-(β*q))) := by
    linarith only [congrArg (fun z => S*z) he]
  apply le_of_mul_le_mul_left _ (mul_pos hΛ hS)
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ β*y*V*S by positivity),
    congrArg (fun z => exp ((1-β)*q)*S*z) h1,congrArg (fun z => V*(1+r)^2*z) h2]

theorem reg8_tiny_cost (hb : 0 < β) (hb0 : β ≤ 0.000000000001)
    (hq : 0 < q) (hcut : β*q ≤ 0.005)
    (hS : 0 < S) (hV : 0 < V) (hy : 0 < y)
    (hr : 0 ≤ r) (hr' : r ≤ 400*(β*q))
    (hS2 : 1.05 ≤ β*S^2) (hSq : y*S ≤ q) (hVq : y*V ≤ q+y^2/2)
    (hspan : V-S ≤ y) (htrap : y*(S+V)-2*q ≤ y^3)
    (ht : exp ((1-β)*q)*S*(exp (β*q)-1-β*y*V) ≤
      V*(1+r)^2*(β*y*S-1+exp (-(β*q)))) : False := by
  let z := β*q
  let A := exp z-1-β*y*V
  let D := β*y*S-1+exp (-z)
  have hz : 0 < z := mul_pos hb hq
  have hS1 : 100000 ≤ S := by
    by_contra! h
    linarith only [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hS.le
      (show 2 ≠ 0 by decide)) hb,hb0,hS2]
  have hyz : y ≤ z*S := by
    apply le_of_mul_le_mul_right _ hS
    unfold z
    linarith only [hSq,mul_le_mul_of_nonneg_left hS2 hq.le,hq]
  have hy2 : 1.05*(β*y^2) ≤ z^2 := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_left hS2 (show 0 ≤ β*y^2 by positivity),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hy hS).le hSq 2)
        (sq_nonneg β)]
  have hy1 : y ≤ q/100000 := by
    linarith only [mul_le_mul_of_nonneg_left hS1 hy.le,hSq]
  have hA : 0.02*z^2 ≤ A := by
    unfold A z
    unfold z at hy2
    linarith only [edge_exp_three (mul_pos hb hq),pow_pos (mul_pos hb hq) 3,
      mul_le_mul_of_nonneg_left hVq hb.le,hy2,sq_nonneg (β*q),
      mul_nonneg hb.le (sq_nonneg y)]
  have hA0 := lt_of_lt_of_le (by positivity : 0 < 0.02*z^2) hA
  have hD : D ≤ (1+0.001*q)*A := by
    have he := self_le_sinh_iff.mpr hz.le
    rw [sinh_eq] at he
    have hw : D-A ≤ β*y^3 := by
      unfold D A
      unfold z at he ⊢
      linarith only [he,mul_le_mul_of_nonneg_left htrap hb.le]
    have h3 : β*y^2 ≤ z^2 := by
      linarith only [hy2,mul_nonneg hb.le (sq_nonneg y)]
    have h4 : β*y^3 ≤ q*z^2/100000 := by
      have hk := mul_le_mul h3 hy1 hy.le (sq_nonneg _)
      linarith only [hk]
    have h5 : 0.02*(q*z^2) ≤ q*A := by
      linarith only [mul_le_mul_of_nonneg_left hA hq.le]
    have h6 : q*z^2/100000 ≤ 0.001*(q*A) := calc
      q*z^2/100000 = (1/100000)*(q*z^2) := by ring
      _ ≤ (0.001*0.02)*(q*z^2) := mul_le_mul_of_nonneg_right (by norm_num)
        (mul_pos hq (sq_pos_of_pos hz)).le
      _ = 0.001*(0.02*(q*z^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by norm_num)
    calc
      D = A + (D-A) := by ring
      _ ≤ A + 0.001*(q*A) := add_le_add le_rfl (hw.trans (h4.trans h6))
      _ = _ := by ring
  have hV1 : V ≤ (1+z)*S := by linarith only [hspan,hyz]
  have hbound : V*(1+r)^2 ≤ (1+0.01*q)*S := by
    have hv : V ≤ 2*S := by
      change z ≤ 0.005 at hcut
      linarith only [hV1,mul_le_mul_of_nonneg_right hcut hS.le,hS]
    have hr2 : r ≤ 2 := by linarith only [hr',hcut]
    have hh : V*(1+r)^2 ≤ (1+4000*z)*S := by
      change r ≤ 400*z at hr'
      linarith only [hV1,mul_le_mul_of_nonneg_left hr2 (mul_nonneg hV.le hr),
        mul_le_mul_of_nonneg_right hv hr,mul_le_mul_of_nonneg_right hr' hS.le,
        mul_pos hz hS]
    unfold z at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hb0 (mul_pos hq hS).le,mul_pos hq hS]
  have he : (1+0.01*q)*(1+0.001*q) < exp ((1-β)*q) := by
    have hw : 0.9*q ≤ (1-β)*q := by
      linarith only [mul_le_mul_of_nonneg_right hb0 hq.le,hq]
    linarith only [(profile_tiny_exp (show 0 < 0.9*q by positivity)).1,
      exp_le_exp.mpr hw,hq,sq_nonneg q]
  change exp ((1-β)*q)*S*A ≤ V*(1+r)^2*D at ht
  have hh : V*(1+r)^2*D < exp ((1-β)*q)*S*A := calc
    V*(1+r)^2*D ≤ V*(1+r)^2*((1+0.001*q)*A) :=
      mul_le_mul_of_nonneg_left hD (mul_nonneg hV.le (sq_nonneg (1+r)))
    _ ≤ (1+0.01*q)*S*((1+0.001*q)*A) :=
      mul_le_mul_of_nonneg_right hbound (show 0 ≤ (1+0.001*q)*A by positivity)
    _ = ((1+0.01*q)*(1+0.001*q))*(S*A) := by ring
    _ < exp ((1-β)*q)*(S*A) := mul_lt_mul_of_pos_right he (mul_pos hS hA0)
    _ = _ := by ring
  exact not_lt.mpr ht hh

end Selection


