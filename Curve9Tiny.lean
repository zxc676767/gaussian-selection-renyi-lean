import Low8Contact

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h T η β x y p q V S r : ℝ} {i j k : Fin n}

theorem curve9_ratio (hb : 0 < β) (hx : 0 < x) (hy : 0 < y)
    (hS : 0 < S) (hSq : y*S ≤ q) (hp : p ≤ S*x) (hgap : 1/3 ≤ β*p) :
    y/x ≤ 3*(β*q) := by
  rw [div_le_iff₀ hx]
  apply le_of_mul_le_mul_right _ hS
  have he : 1/3 ≤ β*(S*x) := hgap.trans (mul_le_mul_of_nonneg_left hp hb.le)
  linarith only [mul_le_mul_of_nonneg_left hSq (show 0 ≤ β*(S*x) by positivity),
    mul_le_mul_of_nonneg_left he (mul_pos hy hS).le]

set_option maxHeartbeats 700000 in
theorem curve9_tiny_cost (hb : 0 < β) (hb0 : β ≤ 1/1000)
    (hq : 0 < q) (hcut : β*q ≤ 0.02)
    (hS : 0 < S) (hV : 0 < V) (hy : 0 < y)
    (hr : 0 ≤ r) (hr' : r ≤ 3*(β*q))
    (hS2 : 2.2 ≤ (β*S^2-1)*S) (hSq : y*S ≤ q) (hVq : y*V ≤ q+y^2/2)
    (hspan : V-S ≤ y) (htrap : y*(S+V)-2*q ≤ y^3)
    (ht : exp ((1-β)*q)*S*(exp (β*q)-1-β*y*V) ≤
      V*(1+r)^2*(β*y*S-1+exp (-(β*q)))) : False := by
  let z := β*q
  let A := exp z-1-β*y*V
  let D := β*y*S-1+exp (-z)
  have hz : 0 < z := mul_pos hb hq
  have hw : 1 < β*S^2 := by
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_right h hS.le,hS2]
  have hyz : y ≤ z*S := by
    apply le_of_mul_le_mul_right _ hS
    unfold z
    linarith only [hSq,mul_le_mul_of_nonneg_left hw.le hq.le,hq]
  have hA : β*y^2*(β*S^2-1)/2 ≤ A := by
    unfold A z
    linarith only [edge_exp_three (mul_pos hb hq),pow_pos (mul_pos hb hq) 3,
      mul_le_mul_of_nonneg_left hVq hb.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hy hS).le hSq 2)
        (sq_nonneg β)]
  have hA0 : 0 < A := lt_of_lt_of_le (by have := sub_pos.mpr hw; positivity) hA
  have hD : D ≤ (1+0.91*q)*A := by
    have he := self_le_sinh_iff.mpr hz.le
    rw [sinh_eq] at he
    have hw : D-A ≤ β*y^3 := by
      unfold D A
      unfold z at he ⊢
      linarith only [he,mul_le_mul_of_nonneg_left htrap hb.le]
    have hp := mul_le_mul_of_nonneg_left hS2 (show 0 ≤ β*y^3 by positivity)
    have h1 := mul_le_mul_of_nonneg_left hA (mul_pos hy hS).le
    have h2 := mul_le_mul_of_nonneg_right hSq hA0.le
    have h3 : 0 ≤ q*A := (mul_pos hq hA0).le
    linear_combination hw + 5/11*hp + 10/11*h1 + 10/11*h2 + 1/1100*h3
  have hV1 : V ≤ (1+z)*S := by linarith only [hspan,hyz]
  have hbound : V*(1+r)^2 ≤ (1+0.02*q)*S := by
    have hv : V ≤ 2*S := by
      change z ≤ 0.02 at hcut
      linarith only [hV1,mul_le_mul_of_nonneg_right hcut hS.le,hS]
    have hr2 : r ≤ 1 := by linarith only [hr',hcut]
    have hh : V*(1+r)^2 ≤ (1+19*z)*S := by
      change r ≤ 3*z at hr'
      linarith only [hV1,mul_le_mul_of_nonneg_left hr2 (mul_nonneg hV.le hr),
        mul_le_mul_of_nonneg_right hv hr,mul_le_mul_of_nonneg_right hr' hS.le,
        mul_pos hz hS]
    unfold z at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hb0 (mul_pos hq hS).le,mul_pos hq hS]
  have he : (1+0.02*q)*(1+0.91*q) < exp ((1-β)*q) := by
    have hw : 0.95*q ≤ (1-β)*q := by
      linarith only [mul_le_mul_of_nonneg_right hb0 hq.le,hq]
    linarith only [(profile_tiny_exp (show 0 < 0.95*q by positivity)).1,
      exp_le_exp.mpr hw,hq,sq_nonneg q]
  change exp ((1-β)*q)*S*A ≤ V*(1+r)^2*D at ht
  have hh : V*(1+r)^2*D < exp ((1-β)*q)*S*A := calc
    V*(1+r)^2*D ≤ V*(1+r)^2*((1+0.91*q)*A) :=
      mul_le_mul_of_nonneg_left hD (mul_nonneg hV.le (sq_nonneg (1+r)))
    _ ≤ (1+0.02*q)*S*((1+0.91*q)*A) :=
      mul_le_mul_of_nonneg_right hbound (show 0 ≤ (1+0.91*q)*A by positivity)
    _ = ((1+0.02*q)*(1+0.91*q))*(S*A) := by ring
    _ < exp ((1-β)*q)*(S*A) := mul_lt_mul_of_pos_right he (mul_pos hS hA0)
    _ = _ := by ring
  exact not_lt.mpr ht hh

end Selection
