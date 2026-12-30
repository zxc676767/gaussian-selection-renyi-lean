import Curve10Cost

/-! A high middle score excludes a three-level local minimum throughout
the order window where the single critical point theorem applies. -/
noncomputable section
open Real Set
namespace Selection
variable {β S V x y r q A D : ℝ}

theorem curve10_ref_high_weight (hx : 0 < x) (hy : 0 < y) (hS : 8 ≤ S)
    (hV : 0 < V) (hSq : y*S ≤ q) (hstep : V-S ≤ y)
    (hs : V-(x+y) ≤ 3) (hsv : S ≤ V) (h20 : q ≤ 20) :
    V*(1+y/x)^2 ≤ (1+0.22*q)*S := by
  have hs' : 0 < S := by linarith only [hS]
  have hq : 0 < q := (mul_pos hy hs').trans_le hSq
  have hy' := mul_le_mul_of_nonneg_left hS hy.le
  have h25 : 2.5 ≤ x := by linarith only [hy',hSq,h20,hs,hS,hsv]
  let r := y/x
  have hr : 0 ≤ r := (div_pos hy hx).le
  have hr' : r ≤ 0.05*q := by
    change y/x ≤ 0.05*q
    rw [div_le_iff₀ hx]
    linarith only [hy',hSq,mul_le_mul_of_nonneg_left h25 hq.le]
  have hyz : y ≤ 0.016*q*S := by
    linarith only [hy',hSq,mul_le_mul_of_nonneg_left hS hq.le,hq]
  have hv : V ≤ 1.32*S := by
    linarith only [hstep,hyz,hs',mul_le_mul_of_nonneg_right h20 hs'.le]
  have hr2 : r ≤ 1 := by linarith only [hr',h20]
  change V*(1+r)^2 ≤ (1+0.22*q)*S
  linarith only [hstep,hyz,mul_le_mul_of_nonneg_left hr2 (mul_nonneg hV.le hr),
    mul_le_mul_of_nonneg_right hv hr,mul_le_mul_of_nonneg_right hr' hs'.le,mul_pos hq hs']

theorem curve10_ref_high (hb : 0 < β) (hb0 : β ≤ 1/37)
    (hq : 0 < q) (h20 : q ≤ 20) (hx : 0 < x)
    (hS : 8 ≤ S) (hV : 0 < V) (hy : 0 < y)
    (hSq : y*S ≤ q) (hcap : y*V ≤ q+y^2/2)
    (hspan : V-S ≤ y) (hsv : S ≤ V) (hs : V-(x+y) ≤ 3)
    (hh : 1.11 ≤ β*S^2)
    (htrap : 8 ≤ S → y*(S+V)-2*q ≤ 0.3*y^3)
    (ht : exp ((1-β)*q)*S*(exp (β*q)-1-β*y*V) ≤
      V*(1+y/x)^2*(β*y*S-1+exp (-(β*q)))) : False := by
  let z := β*q
  let A := exp z-1-β*y*V
  let D := β*y*S-1+exp (-z)
  have hs' : 0 < S := by linarith only [hS]
  have hz : 0 < z := mul_pos hb hq
  have hW := curve10_ref_high_weight hx hy hS hV hSq hspan hs hsv h20
  change exp ((1-β)*q)*S*A ≤ V*(1+y/x)^2*D at ht
  have hgap : 0.6 ≤ 0.7*((β*S^2-1)*S) := by
    linarith only [hS,mul_le_mul_of_nonneg_right hh hs'.le]
  have he : (1+0.22*q)*(1+0.7*q) < exp ((1-β)*q) := by
    have h1 : 0.95*q ≤ (1-β)*q := by
      linarith only [hq,mul_le_mul_of_nonneg_right hb0 hq.le]
    linarith only [hq,sq_nonneg q,exp_le_exp.mpr h1,
      (profile_tiny_exp (show 0 < 0.95*q by positivity)).1]
  have hA : β*y^2*(β*S^2-1)/2 ≤ A := by
    unfold A z
    linarith only [(profile_tiny_exp (mul_pos hb hq)).1,
      mul_le_mul_of_nonneg_left hcap hb.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hy hs').le hSq 2)
        (sq_nonneg β)]
  have hh' : 1 < β*S^2 := by linarith only [hh]
  have hA0 : 0 < A := lt_of_lt_of_le (by have := sub_pos.mpr hh'; positivity) hA
  have hd : D-A ≤ 0.3*(β*y^3) := by
    have h := self_le_sinh_iff.mpr hz.le
    rw [sinh_eq] at h
    unfold D A
    unfold z at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_left (htrap hS) hb.le]
  have hD := curve10_trap_gain hb hy hs' (by norm_num : (0:ℝ)<0.7) hSq hA hA0 hd hgap
  exact curve10_trap_cost hq hs' hV hA0 ⟨1+0.7*q,by positivity,hD,he⟩ hW ht

end Selection
