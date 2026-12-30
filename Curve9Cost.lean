import Curve9Gain

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {β S V x y r q A D : ℝ}

theorem curve9_quad_trap (hu : Law u) (c : Fin n → ℝ) (x : ℝ) (hy : 0 < y)
    (hq : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q) :
    y*(gaussianM u c x+gaussianM u c (x+y))-2*q ≤ 0.806*y^3 := by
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
    (fun s => (hd' s).differentiableAt) (K := 29/6) (by
      intro s _
      rw [(hd' s).deriv]
      exact gaussianM_second_reg8 hu c (x+s))
  unfold g F at ht
  rw [add_zero,hq] at ht
  linarith only [ht,pow_pos hy 3]

theorem curve9_trap_gain {a : ℝ}
    (hb : 0 < β) (hy : 0 < y) (hS : 0 < S) (ha : 0 < a)
    (hSq : y*S ≤ q)
    (hA : β*y^2*(β*S^2-1)/2 ≤ A) (hA0 : 0 < A)
    (hd : D-A ≤ 0.806*(β*y^3))
    (hc : 1.612 ≤ a*((β*S^2-1)*S)) :
    D ≤ (1+a*q)*A := by
  have hp := mul_le_mul_of_nonneg_left hc (show 0 ≤ β*y^3 by positivity)
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ a*(y*S) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSq hA0.le) ha.le
  linear_combination hd + 1/2*hp + h1 + h2

theorem curve9_trap_cost
    (hq : 0 < q) (hS : 0 < S) (hV : 0 < V) (hA : 0 < A)
    (hD : ∃ a : ℝ, 0 < a ∧ D ≤ (1+a*q)*A ∧
      (1+0.04*q)*(1+a*q) < exp ((1-β)*q))
    (hW : V*(1+r)^2 ≤ (1+0.04*q)*S)
    (ht : exp ((1-β)*q)*S*A ≤ V*(1+r)^2*D) : False := by
  obtain ⟨a,ha,hd,he⟩ := hD
  have hh : V*(1+r)^2*D < exp ((1-β)*q)*S*A := calc
    V*(1+r)^2*D ≤ V*(1+r)^2*((1+a*q)*A) :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg hV.le (sq_nonneg (1+r)))
    _ ≤ (1+0.04*q)*S*((1+a*q)*A) :=
      mul_le_mul_of_nonneg_right hW (show 0 ≤ (1+a*q)*A by positivity)
    _ = ((1+0.04*q)*(1+a*q))*(S*A) := by ring
    _ < exp ((1-β)*q)*(S*A) := mul_lt_mul_of_pos_right he (mul_pos hS hA)
    _ = _ := by ring
  exact not_lt.mpr ht hh

set_option maxHeartbeats 1000000 in
theorem curve9_cost (hb : 0 < β) (hb0 : β ≤ 1/250)
    (hq : 0 < q) (h20 : β*q ≤ 0.032 ∨ q ≤ 20) (hx : 0 < x)
    (hS : 0 < S) (hV : 0 < V) (hy : 0 < y)
    (hSq : y*S ≤ q) (hVq : y*V ≤ 3*q) (hcap : y*V ≤ q+y^2/2)
    (hspan : V-S ≤ y) (hs : S-(x+y) ≤ 5)
    (hh : 1.11 < β*V^2) (htrap : y*(S+V)-2*q ≤ 0.806*y^3)
    (hjump : 0.032 < β*q → 0.0001*(β*q) ≤ exp (β*q)-1-β*y*V)
    (ht : exp ((1-β)*q)*S*(exp (β*q)-1-β*y*V) ≤
      V*(1+y/x)^2*(β*y*S-1+exp (-(β*q)))) : False := by
  let z := β*q
  let A := exp z-1-β*y*V
  let D := β*y*S-1+exp (-z)
  have hz : 0 < z := mul_pos hb hq
  have h08 : β*q ≤ 0.08 := by
    rcases h20 with h|h
    · linarith only [h]
    linarith only [h,mul_le_mul_of_nonneg_right hb0 hq.le]
  have hw := curve9_score_gap hb hS hV hSq hVq hspan hh h08
  have hr := curve9_small_ratio hb hb0 hx hy hS hSq hs h08 hw
  have hW := curve9_weight hb hb0 hy hS hV hSq hspan h08 hw (div_pos hy hx).le hr
  change exp ((1-β)*q)*S*A ≤ V*(1+y/x)^2*D at ht
  rcases le_or_gt (β*q) 0.032 with hcut|hcut
  · have h1 := curve9_spread_short hb hS hV hy hSq hcap hspan hh hw hcut
    obtain ⟨a,ha,hgap,he⟩ := curve9_absorb hb hb0 hq hS hcut h1
    have hw' : 1 < β*S^2 := by linarith only [h1,hcut]
    have hA : β*y^2*(β*S^2-1)/2 ≤ A := by
      unfold A z
      linarith only [(profile_tiny_exp (mul_pos hb hq)).1,
        mul_le_mul_of_nonneg_left hcap hb.le,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hy hS).le hSq 2)
          (sq_nonneg β)]
    have hA0 : 0 < A := lt_of_lt_of_le (by have := sub_pos.mpr hw'; positivity) hA
    have hd : D-A ≤ 0.806*(β*y^3) := by
      have h := self_le_sinh_iff.mpr hz.le
      rw [sinh_eq] at h
      unfold D A
      unfold z at h ⊢
      linarith only [h,mul_le_mul_of_nonneg_left htrap hb.le]
    have hD := curve9_trap_gain hb hy hS ha hSq hA hA0 hd hgap
    exact curve9_trap_cost hq hS hV hA0 ⟨a,ha,hD,he⟩ hW ht
  have h20' : q ≤ 20 := h20.resolve_left (not_le.mpr hcut)
  have h8 : 8 ≤ q := by linarith only [hcut,mul_le_mul_of_nonneg_right hb0 hq.le]
  have hA : 0.0001*z ≤ A := hjump hcut
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hd : D ≤ z^2/2 := by
    have h : β*y*S ≤ z := by
      unfold z
      linarith only [mul_le_mul_of_nonneg_left hSq hb.le]
    unfold D
    linarith only [h,(profile_tiny_exp hz).2]
  have he : z ≤ 0.004*q := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_right hb0 hq.le]
  have hD : D ≤ (1+20*q)*A := by
    have hp := mul_le_mul_of_nonneg_left hA hq.le
    have hu := mul_le_mul_of_nonneg_left he hz.le
    linear_combination hd + hA0.le + 20*hp + 1/2*hu
  exact curve9_trap_cost hq hS hV hA0
    ⟨20,by norm_num,hD,curve9_large_exp hb0 h8 h20'⟩ hW ht

end Selection
