import Low8Contact

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h T η β x y p q V S r : ℝ} {i j k : Fin n}

theorem unif8_jump_growth (_hb : 0 < β) (hb0 : β ≤ 0.000000001)
    (hq : 0 < q) (hz : 0.005 ≤ β*q) (hr : 0 ≤ r) (hr' : r ≤ 400*(β*q)) :
    (1+r)^2 < 0.0001*exp ((1-β)*q) := by
  have he : 0.5*q ≤ (1-β)*q := by
    linarith only [mul_le_mul_of_nonneg_right hb0 hq.le,hq]
  have hq1 : 5000000 ≤ q := by
    linarith only [mul_le_mul_of_nonneg_right hb0 hq.le,hz]
  have hq2 : 1+r ≤ 2*q := by
    linarith only [hr',hq1,mul_le_mul_of_nonneg_right hb0 hq.le]
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1+r by positivity) hq2 2
  linarith only [hpow,mul_le_mul_of_nonneg_right hq1 (sq_nonneg q),
    edge_exp_three (show 0 < 0.5*q by positivity),exp_le_exp.mpr he,hq,sq_nonneg q]

theorem unif8_jump_cost (hb : 0 < β) (hb0 : β ≤ 0.000000001)
    (hq : 0 < q) (hcut : 0.005 ≤ β*q)
    (hS : 0 < S) (hV : 0 < V) (hy : 0 < y)
    (hr : 0 ≤ r) (hr' : r ≤ 400*(β*q))
    (ha : 0.0001*(β*y*V) ≤ exp (β*q)-1-β*y*V)
    (ht : exp ((1-β)*q)*S*(exp (β*q)-1-β*y*V) ≤
      V*(1+r)^2*(β*y*S-1+exp (-(β*q)))) : False := by
  have he := unif8_jump_growth hb hb0 hq hcut hr hr'
  have hd : β*y*S-1+exp (-(β*q)) ≤ β*y*S := by
    linarith only [exp_le_exp.mpr (neg_nonpos.mpr (mul_pos hb hq).le),exp_zero]
  linarith only [ht,mul_le_mul_of_nonneg_left ha (mul_pos (exp_pos ((1-β)*q)) hS).le,
    mul_le_mul_of_nonneg_left hd (mul_nonneg hV.le (sq_nonneg (1+r))),
    mul_lt_mul_of_pos_right he (show 0 < β*y*V*S by positivity)]

theorem unif8_tiny_cost (hb : 0 < β) (hb0 : β ≤ 0.000000001)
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
  have hS1 : 30000 ≤ S := by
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
  have hy1 : y ≤ q/30000 := by
    linarith only [mul_le_mul_of_nonneg_left hS1 hy.le,hSq]
  have hA : 0.02*z^2 ≤ A := by
    unfold A z
    unfold z at hy2
    linarith only [edge_exp_three (mul_pos hb hq),pow_pos (mul_pos hb hq) 3,
      mul_le_mul_of_nonneg_left hVq hb.le,hy2,sq_nonneg (β*q),
      mul_nonneg hb.le (sq_nonneg y)]
  have hA0 := lt_of_lt_of_le (by positivity : 0 < 0.02*z^2) hA
  have hD : D ≤ (1+0.01*q)*A := by
    have he := self_le_sinh_iff.mpr hz.le
    rw [sinh_eq] at he
    have hw : D-A ≤ β*y^3 := by
      unfold D A
      unfold z at he ⊢
      linarith only [he,mul_le_mul_of_nonneg_left htrap hb.le]
    have h3 : β*y^2 ≤ z^2 := by
      linarith only [hy2,mul_nonneg hb.le (sq_nonneg y)]
    have h4 : β*y^3 ≤ q*z^2/30000 := by
      have hk := mul_le_mul h3 hy1 hy.le (sq_nonneg _)
      linarith only [hk]
    have h5 : 0.02*(q*z^2) ≤ q*A := by
      linarith only [mul_le_mul_of_nonneg_left hA hq.le]
    have h6 : q*z^2/30000 ≤ 0.01*(q*A) := calc
      q*z^2/30000 = (1/30000)*(q*z^2) := by ring
      _ ≤ (0.01*0.02)*(q*z^2) := mul_le_mul_of_nonneg_right (by norm_num)
        (mul_pos hq (sq_pos_of_pos hz)).le
      _ = 0.01*(0.02*(q*z^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by norm_num)
    calc
      D = A + (D-A) := by ring
      _ ≤ A + 0.01*(q*A) := add_le_add le_rfl (hw.trans (h4.trans h6))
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
  have he : (1+0.01*q)*(1+0.01*q) < exp ((1-β)*q) := by
    have hw : 0.9*q ≤ (1-β)*q := by
      linarith only [mul_le_mul_of_nonneg_right hb0 hq.le,hq]
    linarith only [(profile_tiny_exp (show 0 < 0.9*q by positivity)).1,
      exp_le_exp.mpr hw,hq,sq_nonneg q]
  change exp ((1-β)*q)*S*A ≤ V*(1+r)^2*D at ht
  have hh : V*(1+r)^2*D < exp ((1-β)*q)*S*A := calc
    V*(1+r)^2*D ≤ V*(1+r)^2*((1+0.01*q)*A) :=
      mul_le_mul_of_nonneg_left hD (mul_nonneg hV.le (sq_nonneg (1+r)))
    _ ≤ (1+0.01*q)*S*((1+0.01*q)*A) :=
      mul_le_mul_of_nonneg_right hbound (show 0 ≤ (1+0.01*q)*A by positivity)
    _ = ((1+0.01*q)*(1+0.01*q))*(S*A) := by ring
    _ < exp ((1-β)*q)*(S*A) := mul_lt_mul_of_pos_right he (mul_pos hS hA0)
    _ = _ := by ring
  exact not_lt.mpr ht hh

end Selection
