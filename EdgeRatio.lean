import ProfileSingleFinish

/-! Direct lower bounds on the weighted endpoint defect. The only information
about the score on the last interval is a bound on its last value and on its
average. No comparison between first and second derivatives is used. -/
noncomputable section
open Real
namespace Selection

theorem edge_exp_three {z : ℝ} (hz : 0 < z) :
    z+z^2/2+z^3/6 ≤ exp z - 1 := by
  apply sub_nonneg.mp
  refine Profiles.chordNonneg (f := fun t => exp t - 1 - (t + t^2/2+t^3/6))
    (by norm_num) ?_ hz.le
  intro t ht
  have hi := hasDerivAt_id' t
  refine ⟨_, ((hasDerivAt_exp t).sub_const 1).sub
    ((hi.add ((hi.pow 2).div_const 2)).add ((hi.pow 3).div_const 6)),?_⟩
  have h : t+t^2/2 ≤ exp t - 1 := by
    rcases ht.eq_or_lt with e|e
    · rw [← e]; norm_num
    exact (profile_tiny_exp e).1
  norm_num
  linarith only [h]

theorem edge_cubic_ratio {β y V q ρ : ℝ} (hβ : 0.1 ≤ β) (hq : 0 < q)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (h : y*V ≤ q + 0.1*(1/2-ρ)*q^2) :
    (1+ρ*(β*q))*β*y*V ≤ exp (β*q) - 1 := by
  have hb : 0 < β := by linarith only [hβ]
  have hz := mul_pos hb hq
  have ha : β*y*V ≤ β*q + (1/2-ρ)*(β*q)^2 := by
    linarith only [mul_le_mul_of_nonneg_left h hb.le,
      mul_le_mul_of_nonneg_right hβ
        (mul_nonneg (mul_pos hb (sq_pos_of_pos hq)).le (sub_nonneg.mpr hρ'))]
  have hρ2 : ρ*(1/2-ρ) ≤ 1/6 := by nlinarith only [sq_nonneg (ρ-1/4)]
  linarith only [edge_exp_three hz, mul_le_mul_of_nonneg_right hρ2 (pow_pos hz 3).le,
    mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+ρ*(β*q) by positivity)]

def edgePass (β q r m y V : ℝ) : Prop :=
  ∃ d A : ℝ, (d = β*q/2 ∨ d = 1) ∧
    (1+A)*β*y*V ≤ exp (β*q)-1 ∧
    (1+r)^2*d/m + r^2 < exp ((1-β)*q)*A

theorem edge_pass_defect {β p q y r S U V Λ m : ℝ} (hb : 0.1 ≤ β) (hb' : β ≤ 1/4)
    (hp : 0 < p) (hy : 0 < y) (hq : 0 < q)
    (hS : 0 < S) (hU : 0 < U) (hV : 0 < V) (hΛ : 0 < Λ) (hm : 0 < m)
    (hSq : y*S ≤ q) (he : β*y = Λ*(1-exp (-(β*q))))
    (hpass : edgePass β q r m y V) :
    (1+r)^2*(Λ*S-1)/m < exp ((1-β)*q) * (S*exp (β*q)/V - Λ*S) +
      r^2*exp (-((1-β)*p)) * (S*exp (β*(-p))/U - Λ*S) := by
  obtain ⟨d,A,hd,hA,hc⟩ := hpass
  have hb0 : 0 < β := by linarith
  have hz := mul_pos hb0 hq
  have hd' : Λ*S-1 ≤ d*(Λ*S) := by
    rcases hd with e|e
    · rw [e]
      have hh : Λ*(1-exp (-(β*q)))*S ≤ β*q := by
        rw [← he, mul_assoc]
        exact mul_le_mul_of_nonneg_left hSq hb0.le
      apply le_of_mul_le_mul_left _ hz
      linarith only [hh, mul_le_mul_of_nonneg_left (profile_tiny_exp hz).2 (mul_pos hΛ hS).le]
    rw [e]; linarith
  have hL : (1+A)*Λ*V ≤ exp (β*q) := by
    apply le_of_mul_le_mul_left _ (mul_pos hb0 hy)
    have ht : β*y*exp (β*q) = Λ*(exp (β*q)-1) := by
      rw [he,mul_assoc,sub_mul,← exp_add,neg_add_cancel,exp_zero,one_mul]
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_left hA hΛ.le]
  have hA' : A*(Λ*S) ≤ S*exp (β*q)/V - Λ*S := by
    rw [le_sub_iff_add_le,le_div_iff₀ hV]
    linarith only [mul_le_mul_of_nonneg_left hL hS.le]
  have hB : -(Λ*S) ≤ exp (-((1-β)*p)) * (S*exp (β*(-p))/U - Λ*S) := by
    have h1 : exp (-((1-β)*p)) ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by linarith) hp.le))
    rw [mul_sub]
    linarith only [mul_le_mul_of_nonneg_right h1 (mul_pos hΛ hS).le,
      mul_pos (exp_pos (-((1-β)*p))) (div_pos (mul_pos hS (exp_pos (β*(-p)))) hU)]
  refine lt_of_le_of_lt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (sq_nonneg (1+r))) hm.le) ?_
  have hc' := mul_lt_mul_of_pos_right hc (mul_pos hΛ hS)
  rw [add_mul, div_mul_eq_mul_div] at hc'
  rw [← mul_assoc ((1+r)^2) d]
  linarith only [hc', mul_le_mul_of_nonneg_left hA' (exp_pos ((1-β)*q)).le,
    mul_le_mul_of_nonneg_left hB (sq_nonneg r)]

theorem edge_window {β q y V r m ρ R z E D : ℝ} (hβ : 0.1 ≤ β) (hβ' : β ≤ 1/4)
    (hq : 0 < q) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (hV : y*V ≤ q + 0.1*(1/2-ρ)*q^2)
    (hR : r ≤ R) (hD : 0 < D) (hm : D ≤ m)
    (hz : z ≤ 0.1*q) (hE : E ≤ exp (3*q/4))
    (hE' : (1+R)^2/2 < E*ρ*D)
    (hc : (1+R)^2/2*z + R^2*D < E*ρ*D*z) :
    edgePass β q r m y V := by
  have hb : 0 < β := by linarith only [hβ]
  have hz' : z ≤ β*q := hz.trans (mul_le_mul_of_nonneg_right hβ hq.le)
  refine ⟨β*q/2,ρ*(β*q),Or.inl rfl, edge_cubic_ratio hβ hq hρ hρ' hV,?_⟩
  have he : E ≤ exp ((1-β)*q) :=
    hE.trans (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hβ' hq.le]))
  apply lt_of_le_of_lt (add_le_add
    (div_le_div₀ (by positivity : 0 ≤ (1+R)^2*(β*q/2))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show 1+r ≤ 1+R by linarith) 2)
      (by positivity : 0 ≤ β*q/2)) hD hm)
    (pow_le_pow_left₀ hr hR 2))
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right he (by positivity))
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ hD]
  linarith only [hc, mul_le_mul_of_nonneg_right hE'.le (sub_nonneg.mpr hz')]

theorem edge_exp_lower {q E : ℝ} (n : ℕ) (hn : (n : ℝ) ≤ 3*q/4)
    (he : E ≤ 2.7^n) : E ≤ exp (3*q/4) := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show (2.7:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) n
  rw [← exp_nat_mul, mul_one] at h
  exact he.trans (h.trans (exp_le_exp.mpr hn))

theorem edge_exp_one {q : ℝ} (hq : 1 ≤ q) :
    0.5 + 1.5*q ≤ exp (3*q/4) := by
  have h : (2:ℝ) ≤ exp (3/4) := by
    apply le_trans _ (SharpGap.pade_exp _)
    norm_num [SharpGap.num, SharpGap.den]
  have hh := mul_le_mul h (add_one_le_exp (3*q/4-3/4)) (by linarith) (exp_pos _).le
  rw [← exp_add,add_sub_cancel] at hh
  linarith only [hh]

theorem edge_many_window {β q y V x m : ℝ} (hβ : 0.1 ≤ β) (hβ' : β ≤ 1/4)
    (hq : 1 ≤ q) (hq' : q ≤ 10.5) (hx : 0 < x) (hy : 0 < y)
    (hg : 3.75 ≤ x+y) (hm : 2 ≤ m)
    (hV : y*V ≤ q+y^2/2) (h1 : y ≤ 3) (h2 : 5*y-y^2/2 ≤ q) :
    edgePass β q (y/x) m y V := by
  have hq0 : 0 < q := by linarith
  obtain ⟨hs,ht,hu⟩ := Profiles.ratioGeometry hy hx hg (fun _ => ⟨h1,h2⟩)
  have hr := (div_pos hy hx).le
  rcases le_total q 4 with h|h
  · have hy1 : y ≤ 1 := by
      by_contra! hy1
      linarith only [h,h2,hy1,mul_nonneg (sub_nonneg.mpr hy1.le) (sub_nonneg.mpr h1)]
    have hy2 : 4.5*y ≤ q := by linarith only [h2,mul_le_mul_of_nonneg_right hy1 hy.le]
    refine edge_window hβ hβ' hq0 hr (by norm_num : (0:ℝ) ≤ 0.25) (by norm_num) ?_
      (show y/x ≤ q/12 by linarith only [hs h]) (by norm_num) hm (le_refl _)
      (edge_exp_one hq) ?_ ?_
    · linarith only [hV,pow_le_pow_left₀ (by positivity) hy2 2,sq_nonneg q]
    · linarith only [hq,mul_le_mul_of_nonneg_right h hq0.le]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg q),
      mul_le_mul_of_nonneg_right hq hq0.le,hq0]
  rcases le_total q 7 with h7|h7
  · have hy1 : y ≤ 1.8 := by
      by_contra! hy1
      linarith only [h7,h2,hy1,mul_nonneg (sub_nonneg.mpr hy1.le) (sub_nonneg.mpr h1)]
    have hy2 : 4.1*y ≤ q := by linarith only [h2,mul_le_mul_of_nonneg_right hy1 hy.le]
    refine edge_window hβ hβ' hq0 hr (by norm_num : (0:ℝ) ≤ 0.2) (by norm_num) ?_
      (ht h7) (by norm_num) hm (show 0.4 ≤ 0.1*q by linarith)
      (edge_exp_lower (E := 19) 3 (by push_cast; linarith) (by norm_num))
      (by norm_num) (by norm_num)
    linarith only [hV,pow_le_pow_left₀ (by positivity) hy2 2,sq_nonneg q]
  have hy2 : 3.5*y ≤ q := by linarith only [h2,mul_le_mul_of_nonneg_right h1 hy.le]
  have hv : y*V ≤ q + 0.1*(1/2-0.08)*q^2 := by
    linarith only [hV,pow_le_pow_left₀ (by positivity) hy2 2,sq_nonneg q]
  rcases le_total q 9 with h9|h9
  · have hy1 : y ≤ 2.5 := by
      by_contra! hy1
      linarith only [h9,h2,hy1,mul_nonneg (sub_nonneg.mpr hy1.le) (sub_nonneg.mpr h1)]
    have hr2 : y/x ≤ 2 := (div_le_iff₀ hx).mpr (by linarith)
    exact edge_window hβ hβ' hq0 hr (by norm_num) (by norm_num) hv hr2 (by norm_num) hm
      (show 0.7 ≤ 0.1*q by linarith)
      (edge_exp_lower (E := 140) 5 (by push_cast; linarith) (by norm_num))
      (by norm_num) (by norm_num)
  exact edge_window hβ hβ' hq0 hr (by norm_num) (by norm_num) hv (hu hq') (by norm_num) hm
    (show 0.9 ≤ 0.1*q by linarith)
    (edge_exp_lower (E := 380) 6 (by push_cast; linarith) (by norm_num))
    (by norm_num) (by norm_num)

theorem edge_single_window {β q y V x m : ℝ} (hβ : 0.1 ≤ β) (hβ' : β ≤ 1/4)
    (hq : 1 ≤ q) (hx : 0 < x) (hy : 0 < y)
    (hg : 21/4 < x+y) (hm : 1 ≤ m)
    (hV : y*V ≤ q+y^2/3) (h1 : y ≤ 4.63) (h2 : 5*y-y^2/3 ≤ q) :
    edgePass β q (y/x) m y V := by
  have hq0 : 0 < q := by linarith
  have hr := (div_pos hy hx).le
  rcases le_total q 4 with h|h
  · have hy1 : y ≤ 1 := by
      by_contra! hy1
      linarith only [h,h2,hy1,mul_nonneg (sub_nonneg.mpr hy1.le) (sub_nonneg.mpr h1)]
    have hy2 : 4.5*y ≤ q := by linarith only [h2,mul_le_mul_of_nonneg_right hy1 hy.le,hy]
    have hr' : y/x ≤ q/18 := by
      rw [div_le_div_iff₀ hx (by norm_num)]
      linarith only [hy2,mul_le_mul_of_nonneg_left (show 4 ≤ x by linarith) hq0.le]
    refine edge_window hβ hβ' hq0 hr (by norm_num : (0:ℝ) ≤ 0.32) (by norm_num) ?_
      hr' (by norm_num) hm (le_refl _) (edge_exp_one hq) ?_ ?_
    · linarith only [hV,pow_le_pow_left₀ (by positivity) hy2 2,sq_nonneg q]
    · linarith only [hq,mul_le_mul_of_nonneg_right h hq0.le]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg q),
      mul_le_mul_of_nonneg_right hq hq0.le,hq0]
  rcases le_total q 10.5 with h7|h7
  · have hy1 : y ≤ 2.6 := by
      by_contra! hy1
      linarith only [h7,h2,hy1,mul_nonneg (sub_nonneg.mpr hy1.le) (sub_nonneg.mpr h1)]
    have hy2 : 4*y ≤ q := by linarith only [h2,mul_le_mul_of_nonneg_right hy1 hy.le,hy]
    have hr' : y/x ≤ 1 := (div_le_iff₀ hx).mpr (by linarith)
    refine edge_window hβ hβ' hq0 hr (by norm_num : (0:ℝ) ≤ 0.25) (by norm_num) ?_
      hr' (by norm_num) hm (show 0.4 ≤ 0.1*q by linarith)
      (edge_exp_lower (E := 19) 3 (by push_cast; linarith) (by norm_num))
      (by norm_num) (by norm_num)
    linarith only [hV,pow_le_pow_left₀ (by positivity) hy2 2,sq_nonneg q]
  have hy2 : 3.4*y ≤ q := by linarith only [h2,mul_le_mul_of_nonneg_right h1 hy.le,hy]
  have hr' : y/x ≤ 8 := (div_le_iff₀ hx).mpr (by linarith)
  refine edge_window hβ hβ' hq0 hr (by norm_num : (0:ℝ) ≤ 0.2) (by norm_num) ?_
    hr' (by norm_num) hm (show 1 ≤ 0.1*q by linarith)
    (edge_exp_lower (E := 1000) 7 (by push_cast; linarith) (by norm_num))
    (by norm_num) (by norm_num)
  linarith only [hV,pow_le_pow_left₀ (by positivity) hy2 2,sq_nonneg q]

end Selection
