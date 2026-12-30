import Curve10RefGain

/-! Trade the endpoint defect against the exponential mass ratio, using
the last secant instead of the middle score to price the quadratic gain. -/
noncomputable section
open Real Set
namespace Selection
variable {β S V x y r q A D z c f : ℝ}

theorem curve10_ref_trade (hS : 0 < S) (hV : 0 < V) (hA : 0 < A)
    (hc : 0 < c) (hD : D ≤ c*A)
    (hW : V*(1+r)^2 ≤ f*S) (he : f*c < exp ((1-β)*q))
    (ht : exp ((1-β)*q)*S*A ≤ V*(1+r)^2*D) : False := by
  have hh : V*(1+r)^2*D < exp ((1-β)*q)*S*A := calc
    V*(1+r)^2*D ≤ V*(1+r)^2*(c*A) :=
      mul_le_mul_of_nonneg_left hD (mul_nonneg hV.le (sq_nonneg (1+r)))
    _ ≤ f*S*(c*A) := mul_le_mul_of_nonneg_right hW (show 0 ≤ c*A by positivity)
    _ = f*c*(S*A) := by ring
    _ < exp ((1-β)*q)*(S*A) := mul_lt_mul_of_pos_right he (mul_pos hS hA)
    _ = _ := by ring
  exact not_lt.mpr ht hh

theorem curve10_ref_quadratic (hb : 0 < β)
    (hS : 0 < S) (hV : 0 < V) (hy : 0 < y)
    (hSq : y*S ≤ q) (hcap : y*V ≤ q+y^2/2)
    (hh : 1.11 < β*V^2) (hw : 1.11-2*(β*q) ≤ β*S^2)
    (hz : β*q ≤ 0.06) :
    β*y^2*(0.108-β*q)/2 ≤ exp (β*q)-1-β*y*V := by
  have hp : 0 < β*y^2 := by positivity
  have hy2 : β*y^2 ≤ 0.004 := by
    have he := (mul_le_mul_of_nonneg_left hSq hb.le).trans hz
    have hle : 0.99 ≤ β*S^2 := by linarith only [hw,hz]
    linarith only [pow_le_pow_left₀ (show 0 ≤ β*(y*S) by positivity) he 2,
      mul_le_mul_of_nonneg_left hle hp.le]
  have hv : β*y*V ≤ β*q+0.002 := by
    linarith only [mul_le_mul_of_nonneg_left hcap hb.le,hy2]
  have hi : y^2*V^2 - y^3*V ≤ q^2 := by
    linarith only [sq_nonneg (q-y*V),mul_le_mul_of_nonneg_left hcap (mul_pos hy hV).le]
  have hq := (mul_pos hy hS).trans_le hSq
  linarith only [(profile_tiny_exp (mul_pos hb hq)).1,
    mul_le_mul_of_nonneg_left hcap hb.le,
    mul_le_mul_of_nonneg_left hi (sq_nonneg β),
    mul_le_mul_of_nonneg_left hv hp.le,
    mul_le_mul_of_nonneg_left hh.le hp.le]

theorem curve10_ref_trap_gain (hb : 0 < β) (hy : 0 < y) (hS : 0 < S) (ha : 0 < c)
    (hSq : y*S ≤ q)
    (hA : β*y^2*(0.108-β*q)/2 ≤ A) (hA0 : 0 < A)
    (hd : D-A ≤ 0.3*(β*y^3))
    (hc : 0.6 ≤ c*((0.108-β*q)*S)) :
    D ≤ (1+c*q)*A := by
  have hp := mul_le_mul_of_nonneg_left hc (show 0 ≤ β*y^3 by positivity)
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ c*(y*S) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSq hA0.le) ha.le
  linear_combination hd + 1/2*hp + h1 + h2

theorem curve10_ref_exp_gain (hb0 : β ≤ 1/70) (hq : 0 < q) (h4 : 4 ≤ q) :
    8*q < exp ((1-β)*q) ∧ (8 ≤ q → 11*(4*q) < exp ((1-β)*q)) := by
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 3
  rw [← exp_nat_mul] at h1
  norm_num at h1
  have h3 := mul_le_mul h1 (add_one_le_exp 0.9) (by norm_num) (exp_pos _).le
  rw [← exp_add,show (3:ℝ)+0.9=3.9 by norm_num] at h3
  have h2 : 3.9 ≤ (1-β)*q := by
    linarith only [h4,mul_le_mul_of_nonneg_right hb0 hq.le]
  have h5 := mul_le_mul (show 37 ≤ exp 3.9 by linarith only [h3])
    (add_one_le_exp ((1-β)*q-3.9)) (by linarith only [h2]) (exp_pos _).le
  rw [← exp_add,show 3.9+((1-β)*q-3.9)=(1-β)*q by ring] at h5
  constructor
  · linarith only [h5,h4,mul_le_mul_of_nonneg_right hb0 hq.le]
  intro h8
  have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 7
  rw [← exp_nat_mul] at h6
  norm_num at h6
  have h7 : 7 ≤ (1-β)*q := by
    linarith only [h8,mul_le_mul_of_nonneg_right hb0 hq.le]
  have h9 := mul_le_mul (show 1000 ≤ exp 7 by linarith only [h6])
    (add_one_le_exp ((1-β)*q-7)) (by linarith only [h7]) (exp_pos _).le
  rw [← exp_add,show 7+((1-β)*q-7)=(1-β)*q by ring] at h9
  linarith only [h9,h8,mul_le_mul_of_nonneg_right hb0 hq.le]

set_option maxHeartbeats 1000000 in
theorem curve10_ref_cost (hb : 0 < β) (hb0 : β ≤ 1/70)
    (hq : 0 < q) (h20 : β*q ≤ 0.06 ∨ q ≤ 20) (hx : 0 < x)
    (hS : 0 < S) (hV : 0 < V) (hy : 0 < y)
    (hSq : y*S ≤ q) (hcap : y*V ≤ q+y^2/2)
    (hspan : V-S ≤ y) (hsv : S ≤ V) (hs : V-(x+y) ≤ 3)
    (hh : 1.11 < β*V^2) (hsp : V^2-S^2 ≤ 2*q)
    (htrap : 8 ≤ S → y*(S+V)-2*q ≤ 0.3*y^3)
    (hjump : 0.06 < β*q → 0.0019*(β*q) ≤ exp (β*q)-1-β*y*V)
    (ht : exp ((1-β)*q)*S*(exp (β*q)-1-β*y*V) ≤
      V*(1+y/x)^2*(β*y*S-1+exp (-(β*q)))) : False := by
  let z := β*q
  let A := exp z-1-β*y*V
  let D := β*y*S-1+exp (-z)
  have hz : 0 < z := mul_pos hb hq
  have hw : 1.11-2*(β*q) ≤ β*S^2 := by
    linarith only [hh,mul_le_mul_of_nonneg_left hsp hb.le]
  have hW (hle : β*q ≤ 0.12) :=
    curve10_ref_weight hb hb0 hx hy hS hV hSq hspan
      (by linarith only [hs,hsv]) hle (by linarith only [hw,hle])
  change exp ((1-β)*q)*S*A ≤ V*(1+y/x)^2*D at ht
  rcases le_or_gt (β*q) 0.06 with hcut|hcut
  · obtain ⟨a,ha,hgap,he⟩ := curve10_ref_absorb hb0 hq hS hcut hw
    have h8 : 8 ≤ S := by
      by_contra! he
      have h2 := mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ he hS.le (show (2:ℕ) ≠ 0 by decide)) hb
      linarith only [hw,hcut,h2,hb0]
    have hA : β*y^2*(0.108-β*q)/2 ≤ A :=
      curve10_ref_quadratic hb hS hV hy hSq hcap hh hw hcut
    have hA0 : 0 < A := lt_of_lt_of_le
      (by have : 0 < 0.108-β*q := by linarith only [hcut]
          positivity) hA
    have hd : D-A ≤ 0.3*(β*y^3) := by
      have h := self_le_sinh_iff.mpr hz.le
      rw [sinh_eq] at h
      unfold D A
      unfold z at h ⊢
      linarith only [h,mul_le_mul_of_nonneg_left (htrap h8) hb.le]
    have hD := curve10_ref_trap_gain hb hy hS ha hSq hA hA0 hd hgap
    exact curve10_ref_trade hS hV hA0 (by positivity : 0 < 1+a*q) hD
      (hW (by linarith only [hcut])) he ht
  have h20' : q ≤ 20 := h20.resolve_left (not_le.mpr hcut)
  have h4 : 4 ≤ q := by linarith only [hcut,mul_le_mul_of_nonneg_right hb0 hq.le]
  have hA : 0.0019*z ≤ A := hjump hcut
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hd : D ≤ z^2/2 := by
    have h : β*y*S ≤ z := by
      unfold z
      linarith only [mul_le_mul_of_nonneg_left hSq hb.le]
    unfold D
    linarith only [h,(profile_tiny_exp hz).2]
  have he : z ≤ 0.0152*q := by
    unfold z
    linarith only [hq,mul_le_mul_of_nonneg_right hb0 hq.le]
  have hD : D ≤ 4*q*A := by
    have hp := mul_le_mul_of_nonneg_left hA hq.le
    have hu := mul_le_mul_of_nonneg_left he hz.le
    linear_combination hd + 4*hp + 1/2*hu
  obtain ⟨e1,e2⟩ := curve10_ref_exp_gain hb0 hq h4
  rcases le_total q 8 with h8|h8
  · have hW' := hW (by linarith only [h8,mul_le_mul_of_nonneg_right hb0 hq.le])
    have hh : (1+0.12*q)*(4*q) < exp ((1-β)*q) := by
      linarith only [mul_le_mul_of_nonneg_right h8 hq.le,e1,hq]
    exact curve10_ref_trade hS hV hA0 (by positivity : 0 < 4*q) hD hW' hh ht
  have hl : 0.53 ≤ β*S^2 := by
    linarith only [hw,h20',mul_le_mul_of_nonneg_right hb0 hq.le]
  have hW' := curve10_ref_weight_large hb hb0 hx hy hS hV hSq hspan hs h20' hh hl
  exact curve10_ref_trade hS hV hA0 (by positivity : 0 < 4*q) hD hW' (e2 h8) ht

end Selection
