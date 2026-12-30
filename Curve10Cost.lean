import Curve10Gain

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {β S V x y r q A D : ℝ}

theorem curve10_quad_trap (hu : Law u) (c : Fin n → ℝ) (x : ℝ) (hy : 0 < y)
    (hq : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q) :
    8 ≤ gaussianM u c x →
    y*(gaussianM u c x+gaussianM u c (x+y))-2*q ≤ 0.3*y^3 := by
  intro h8
  let F := fun s => logGap (gaussianJ u c) (x+s)
  let g := fun s => gaussianM u c (x+s)
  have h (s : ℝ) : HasDerivAt F (g s) s := by
    simpa only [F,g,Function.comp_def,mul_one] using
      (gaussianLogGap_deriv hu c (x+s)).comp s ((hasDerivAt_id' s).const_add x)
  have hd (s : ℝ) : HasDerivAt g (deriv (gaussianM u c) (x+s)) s := by
    simpa only [g,Function.comp_def,mul_one] using
      (((gaussianM_smooth hu c).1 (x+s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_add x))
  have he : deriv g = fun s => deriv (gaussianM u c) (x+s) := funext fun s => (hd s).deriv
  have hd' (s : ℝ) : HasDerivAt (deriv g) (deriv (deriv (gaussianM u c)) (x+s)) s := by
    rw [he]
    simpa only [Function.comp_def,mul_one] using
      (((gaussianM_smooth hu c).2 (x+s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_add x))
  have ht := edge_trap_bound hy h (fun s => (hd s).differentiableAt)
    (fun s => (hd' s).differentiableAt) (K := 1.8) (by
      intro s hs
      rw [(hd' s).deriv]
      exact gaussianM_second_curve10 hu c (x+s)
        ((show 6 ≤ gaussianM u c x by linarith only [h8]).trans
          ((gaussianM_increasing hu c).monotone (le_add_of_nonneg_right hs.1))))
  unfold g F at ht
  rw [add_zero,hq] at ht
  linarith only [ht,pow_pos hy 3]

theorem curve10_trap_gain {a : ℝ}
    (hb : 0 < β) (hy : 0 < y) (hS : 0 < S) (ha : 0 < a)
    (hSq : y*S ≤ q)
    (hA : β*y^2*(β*S^2-1)/2 ≤ A) (hA0 : 0 < A)
    (hd : D-A ≤ 0.3*(β*y^3))
    (hc : 0.6 ≤ a*((β*S^2-1)*S)) :
    D ≤ (1+a*q)*A := by
  have hp := mul_le_mul_of_nonneg_left hc (show 0 ≤ β*y^3 by positivity)
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ a*(y*S) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSq hA0.le) ha.le
  linear_combination hd + 1/2*hp + h1 + h2

theorem curve10_trap_cost
    (_hq : 0 < q) (hS : 0 < S) (hV : 0 < V) (hA : 0 < A)
    (hD : ∃ a : ℝ, 0 < a ∧ D ≤ a*A ∧
      (1+0.22*q)*a < exp ((1-β)*q))
    (hW : V*(1+r)^2 ≤ (1+0.22*q)*S)
    (ht : exp ((1-β)*q)*S*A ≤ V*(1+r)^2*D) : False := by
  obtain ⟨a,ha,hd,he⟩ := hD
  have hh : V*(1+r)^2*D < exp ((1-β)*q)*S*A := calc
    V*(1+r)^2*D ≤ V*(1+r)^2*(a*A) :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg hV.le (sq_nonneg (1+r)))
    _ ≤ (1+0.22*q)*S*(a*A) :=
      mul_le_mul_of_nonneg_right hW (show 0 ≤ a*A by positivity)
    _ = ((1+0.22*q)*a)*(S*A) := by ring
    _ < exp ((1-β)*q)*(S*A) := mul_lt_mul_of_pos_right he (mul_pos hS hA)
    _ = _ := by ring
  exact not_lt.mpr ht hh

set_option maxHeartbeats 1000000 in
theorem curve10_cost (hb : 0 < β) (hb0 : β ≤ 1/100)
    (hq : 0 < q) (h20 : β*q ≤ 0.04 ∨ q ≤ 20) (hx : 0 < x)
    (hS : 0 < S) (hV : 0 < V) (hy : 0 < y)
    (hSq : y*S ≤ q) (hVq : y*V ≤ 3*q) (hcap : y*V ≤ q+y^2/2)
    (hspan : V-S ≤ y) (hs : S-(x+y) ≤ 3)
    (hh : 1.11 < β*V^2) (htrap : 8 ≤ S → y*(S+V)-2*q ≤ 0.3*y^3)
    (hjump : 0.04 < β*q → 0.0008*(β*q) ≤ exp (β*q)-1-β*y*V)
    (ht : exp ((1-β)*q)*S*(exp (β*q)-1-β*y*V) ≤
      V*(1+y/x)^2*(β*y*S-1+exp (-(β*q)))) : False := by
  let z := β*q
  let A := exp z-1-β*y*V
  let D := β*y*S-1+exp (-z)
  have hz : 0 < z := mul_pos hb hq
  have h08 : β*q ≤ 0.2 := by
    rcases h20 with h|h
    · linarith only [h]
    linarith only [h,mul_le_mul_of_nonneg_right hb0 hq.le]
  obtain ⟨hw,hsmall⟩ := curve10_spread hb hS hV hy hSq hVq hcap hspan hh h08
  obtain ⟨h8,hW⟩ := curve10_weight hb hb0 hx hy hS hV hSq hspan hs h08 hw
  change exp ((1-β)*q)*S*A ≤ V*(1+y/x)^2*D at ht
  rcases le_or_gt (β*q) 0.04 with hcut|hcut
  · have h1 := hsmall hcut
    obtain ⟨a,ha,hgap,he⟩ := curve10_absorb hb0 hq hS hcut h1
    have hw' : 1 < β*S^2 := by linarith only [h1,hcut]
    have hA : β*y^2*(β*S^2-1)/2 ≤ A := by
      unfold A z
      linarith only [(profile_tiny_exp (mul_pos hb hq)).1,
        mul_le_mul_of_nonneg_left hcap hb.le,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hy hS).le hSq 2)
          (sq_nonneg β)]
    have hA0 : 0 < A := lt_of_lt_of_le (by have := sub_pos.mpr hw'; positivity) hA
    have hd : D-A ≤ 0.3*(β*y^3) := by
      have h := self_le_sinh_iff.mpr hz.le
      rw [sinh_eq] at h
      unfold D A
      unfold z at h ⊢
      linarith only [h,mul_le_mul_of_nonneg_left (htrap h8) hb.le]
    have hD := curve10_trap_gain hb hy hS ha hSq hA hA0 hd hgap
    exact curve10_trap_cost hq hS hV hA0 ⟨1+a*q,by positivity,hD,he⟩ hW ht
  have h20' : q ≤ 20 := h20.resolve_left (not_le.mpr hcut)
  have h4 : 4 ≤ q := by linarith only [hcut,mul_le_mul_of_nonneg_right hb0 hq.le]
  have hA : 0.0008*z ≤ A := hjump hcut
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hd : D ≤ z^2/2 := by
    have h : β*y*S ≤ z := by
      unfold z
      linarith only [mul_le_mul_of_nonneg_left hSq hb.le]
    unfold D
    linarith only [h,(profile_tiny_exp hz).2]
  have he : z ≤ 0.01*q := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_right hb0 hq.le]
  have hD : D ≤ 6.25*q*A := by
    have hp := mul_le_mul_of_nonneg_left hA hq.le
    have hu := mul_le_mul_of_nonneg_left he hz.le
    linear_combination hd + 25/4*hp + 1/2*hu
  exact curve10_trap_cost hq hS hV hA0
    ⟨6.25*q,by positivity,hD,curve10_large_exp hb0 h4 h20'⟩ hW ht

end Selection
