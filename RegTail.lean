import EdgeCombine

/-! The logarithmic tail is impossible even without a terminal score
cutoff. On the tiny first interval a bound on p*y controls S, and the
earlier cancellation argument then applies without a hypothesis on V. -/
noncomputable section
open Real Set
namespace Selection

theorem reg_tail_score {β x y S p q : ℝ} (hb : 0.1 ≤ β)
    (hx : 0 < x) (hx' : x ≤ 0.1) (hy : 0 < y) (hp : 0 < p)
    (hq : 16 ≤ q) (hxS : S*x ≤ p+x^2/2) (hyS : q ≤ S*y+y^2/2)
    (hxy : β*p*y ≤ x) : S ≤ 3 := by
  have hp' : p*y ≤ 10*x := by
    linarith only [hxy,mul_le_mul_of_nonneg_right hb (mul_pos hp hy).le]
  have hh : S*y ≤ 10+0.05*y := by
    apply le_of_mul_le_mul_left _ hx
    linarith only [hp',mul_le_mul_of_nonneg_right hxS hy.le,
      mul_le_mul_of_nonneg_right hx' (mul_pos hx hy).le]
  have hyl : 3.4 ≤ y := by
    by_contra! hy'
    linarith only [hh,hq,hy',hyS,pow_le_pow_left₀ hy.le hy'.le 2]
  apply le_of_mul_le_mul_right _ hy
  linarith only [hh,hyl]

variable {n : ℕ} {u c : Fin n → ℝ} {i j : Fin n} {p q x y β Λ b m : ℝ}

theorem reg_last_cap (hu : Law u) (hy : 0 < y)
    (hr : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q) :
    q ≤ gaussianM u c x*y+y^2/2 := by
  let K := logGap (gaussianJ u c)
  let M := gaussianM u c
  have hd (t : ℝ) : HasDerivAt (fun s => K s-s^2/2) (M t-t) t := by
    convert (gaussianLogGap_deriv hu c t).sub (((hasDerivAt_id' t).pow 2).div_const 2) using 1
    norm_num [M]
  have hxy := lt_add_of_pos_right x hy
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ hxy
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hs : M z-z ≤ M x-x := (gaussianM_difference hu c).antitone hz.1.le
  rw [he,div_le_iff₀ (sub_pos.mpr hxy)] at hs
  change K (x+y)-K x = q at hr
  change q ≤ M x*y+y^2/2
  linarith only [hs,hr]

theorem reg_tail_exclusion (hu : Law u) (hi : i ∈ positiveSupport u)
    (hj : j ∈ positiveSupport u) (hne : i ≠ j)
    (hb : 0 < b) (hp : 0 < p) (hx : 0 < x) (hy : 0 < y)
    (hβ : 0.1 ≤ β) (hβ' : β ≤ 1/4) (hq : 16 ≤ q) (hΛ : 0 < Λ)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q))))
    (hxy : β*p*y ≤ x)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q)
    (hp0 : 9/8*x ≤ p) (hU : gaussianM u c 0*x ≤ p)
    (hsq : y^2 ≤ 4*q) (hSq : y*gaussianM u c x ≤ q)
    (hv : y*gaussianM u c (x+y) ≤ 7*q/3 ∨ (20 ≤ q ∧ y*gaussianM u c (x+y) ≤ 3*q))
    (hm : 1 ≤ m) (hsign : m = 1 ∨ 1 ≤ Λ*gaussianM u c x)
    (hmid : ∀ k ∈ middleLabels (positiveSupport u) i j, c k = -x)
    (hJ : gaussianJ u c (-x) = b)
    (h1 : u i = b*exp p) (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q))
    (ht : let S := gaussianM u c x
          let V := gaussianM u c (x+y)
          let U := gaussianM u c 0
          exp ((1-β)*q)*(S*exp (β*q)/V-Λ*S) +
            (y/x)^2*exp (-((1-β)*p))*(S*exp (β*(-p))/U-Λ*S) ≤
              (1+y/x)^2*(Λ*S-1)/m) : False := by
  have hq0 : 0 < q := by linarith only [hq]
  have hb0 : 0 < β := by linarith only [hβ]
  have hS := gaussianM_pos hu c x
  have hv0 := gaussianM_pos hu c (x+y)
  have hu0 := gaussianM_pos hu c 0
  have hx0 : x < 0.1 := by
    apply edge_narrow hq
    by_contra! hw
    have hc := edge_tail_window hβ hβ' hq hx hm hv hsq hw
    exact (not_le_of_gt (edge_pass_defect hβ hβ' hp hy hq0 hS hu0 hv0 hΛ
      (by linarith only [hm]) hSq hy' hc)) ht
  obtain ⟨hsx,hps⟩ := cone_first hu c hx
  rw [hl] at hsx hps
  have hs := reg_tail_score hβ hx hx0.le hy hp hq hsx (reg_last_cap hu hy hr) hxy
  have hp' : p < 0.3 := by
    linarith only [hps,mul_le_mul_of_nonneg_right hs hx.le,hx0]
  have hmass := edge_smooth_mass hu hi hj hne hb hp' hq0 hmid h1 h2 h3 hs
  have hk := edge_smooth hu hb hJ hs hmass
  obtain ⟨hpu,_,_,htrap⟩ := edge_trap hu hx hl hk
  have he : Λ*gaussianM u c x*(exp (β*p)-1) = β*x*gaussianM u c x := by
    rw [hx']
    ring
  have hd := edge_D_lower hb0 hβ' hp hp'.le hps he
  have hF := edge_tail_cost hβ hβ' hq hy hS hv0 hΛ hd hy' hv
  have hh := edge_cancel hβ hβ' hx hy hu0 ((gaussianM_increasing hu c) hx).le hm hsign
    (by norm_num : (0:ℝ) ≤ 740) hp0 hU hpu hps hsx htrap he rfl ht
  exact edge_tail_contra hq hx0.le hsq hs hF hh

end Selection
