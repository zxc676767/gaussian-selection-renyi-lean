import Anchor11Half

/-! A uniform logarithmic gap bound via strict subinterval comparisons. -/
noncomputable section
open Real Set Filter Profiles
open scoped Topology
namespace Selection

/-! Strict subinterval comparison throughout the lower price interval. -/
section
open Profiles
variable {β x y p q Λ S v w : ℝ}

theorem anchor11_prefix {a f : ℝ → ℝ} (hb : 0 < β) (hp : 0 < p)
    (hS : 0 < S) (hD : 1 < Λ*S)
    (hv : 0 < v) (hvq : v < q) (h0 : f 0 = 1)
    (ha : ∀ t ∈ Icc (-p) q, HasDerivAt a (f t * exp (-(β*t)) / S) t)
    (hf : StrictConvexOn ℝ (Icc (-p) q) f)
    (ht : β*(a q-a 0) = Λ*(1-exp (-(β*q)))) :
    β*(a v-a 0) < Λ*(1-exp (-(β*v))) := by
  have h1 : 0 < 1-exp (-(β*v)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hb hv)))
  have h2 : 0 < exp (-(β*v))-exp (-(β*q)) :=
    sub_pos.mpr (exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hvq hb)))
  let L := β*(a v-a 0)/(1-exp (-(β*v)))
  let R := β*(a q-a v)/(exp (-(β*v))-exp (-(β*q)))
  have he1 : β*(a v-a 0) = L*(exp (-(β*0))-exp (-(β*v))) := by
    rw [mul_zero,neg_zero,exp_zero]
    exact (div_mul_cancel₀ _ h1.ne').symm
  have he2 : β*(a q-a v) = R*(exp (-(β*v))-exp (-(β*q))) :=
    (div_mul_cancel₀ _ h2.ne').symm
  obtain ⟨s,hs,es⟩ := profile_equal_point hv hb hS
    (fun t ht => ha t ⟨(neg_nonpos.mpr hp.le).trans ht.1,ht.2.trans hvq.le⟩) he1
  obtain ⟨t,ht',et⟩ := profile_equal_point hvq hb hS
    (fun t ht => ha t ⟨(neg_nonpos.mpr hp.le).trans (hv.le.trans ht.1),ht.2⟩) he2
  by_contra! hh
  have hl : Λ ≤ L := (le_div_iff₀ h1).mpr hh
  have hr : R ≤ Λ := (div_le_iff₀ h2).mpr (by linarith only [ht,hh])
  have hst := hs.2.trans ht'.1
  have ht0 := hv.trans ht'.1
  have hu := hf.2 ⟨neg_nonpos.mpr hp.le,(hv.trans hvq).le⟩
    ⟨(neg_nonpos.mpr hp.le).trans ht0.le,ht'.2.le⟩ ht0.ne
    (div_pos (sub_pos.mpr hst) ht0) (div_pos hs.1 ht0)
    (by rw [←add_div,sub_add_cancel,div_self ht0.ne'])
  simp only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ ht0.ne',h0,et,es] at hu
  rw [mul_one,show s/t*(R*S)=s*(R*S)/t by ring,←add_div,lt_div_iff₀ ht0] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hS.le) ht0.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hS.le) hs.1.le,
    mul_lt_mul_of_pos_right hD (sub_pos.mpr hst)]

variable {n : ℕ} {u c : Fin n → ℝ}

theorem anchor11_prefix_gaussian (hu : Law u) (hx : 0 < x) (hy : 0 < y)
    (hb : 0 < β) (hp : 0 < p) (hD : 1 < Λ*gaussianM u c x)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (hy' : β*y = Λ*(1-exp (-(β*q))))
    (hreg : ∀ s ∈ Ioo 0 (x+y), 0 < regMargin (gaussianM u c) β s)
    (hw : w ∈ Ioo 0 y)
    (hv : logGap (gaussianJ u c) (x+w) - logGap (gaussianJ u c) x = v) :
    β*w < Λ*(1-exp (-(β*v))) := by
  let a := backMap u c x
  let f := scoreCurve u c β x a
  have hS : 0 < gaussianM u c x := gaussianM_pos hu c x
  have ha1 : a 0 = x := backMap_at hu c x _ _ (by rw [zero_add])
  have ha2 : a q = x+y := backMap_at hu c x _ _ (by linarith only [hr])
  have ha3 : a v = x+w := backMap_at hu c x _ _ (by linarith only [hv])
  have hf0 : f 0 = 1 := by
    change gaussianM u c x*exp (β*0)/gaussianM u c (a 0) = 1
    rw [ha1,mul_zero,exp_zero,mul_one,div_self hS.ne']
  have hh (t) (ht : t ∈ Icc (-p) q) :=
    scoreCurve_back hu c β x a t (backMap_deriv hu c hx hy hl hr t ht)
  have hv0 : 0 < v := by
    rw [←hv]
    exact sub_pos.mpr (backMap_strict hu c (lt_add_of_pos_right _ hw.1))
  have hvq : v < q := by
    rw [←hv,←hr]
    exact sub_lt_sub_right (backMap_strict hu c (show x+w < x+y by linarith only [hw.2])) _
  have h := anchor11_prefix hb hp hS hD hv0 hvq hf0
    (fun t ht => (hh t ht).1) (reg_convex hu hx hy hl hr hreg)
    (by rw [ha2,ha1,add_sub_cancel_left]; exact hy')
  rw [ha3,ha1,add_sub_cancel_left] at h
  exact h
end

/-! Subinterval estimates and the middle defect for the interval 6 ≤ q ≤ 13/2. -/
section
open Profiles
variable {p q x y β Λ S V z w : ℝ}

theorem anchor11_six_p (hq : 6 ≤ q) (hu : q ≤ 6.5) (hb : β ≤ 1/4)
    (hp : 0 < p) (hc : p*(exp q - exp (β*q)) ≤ 2*q+1.1*q^2) : p ≤ 0.135 := by
  have hz : β*q ≤ 9/4 := by
    linarith only [mul_le_mul hb hu (by linarith only [hq] : 0 ≤ q) (by norm_num)]
  have he := (exp_le_exp.mpr hz).trans anchor11_exp9.le
  have ht : 400*(1+q-6) ≤ exp q := by
    have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show (2.718:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 6)
      (add_one_le_exp (q-6)) (by linarith only [hq]) (by positivity)
    rw [←exp_nat_mul,←exp_add,show (↑(6:ℕ):ℝ)*1+(q-6)=q by push_cast;ring] at h
    linarith only [h,hq]
  by_contra! h
  have hh := mul_le_mul h.le (sub_le_sub ht he)
    (show 0 ≤ 400*(1+q-6)-19/2 by linarith only [hq]) hp.le
  linarith only [hh,hc,hq,mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hu)]

theorem anchor11_six_exp : (2.410:ℝ) ≤ exp 0.88 := by
  have ht := inter11_exp_upper (by norm_num : (0:ℝ) ≤ 0.12) (by norm_num)
  rw [show (0.88:ℝ) = 1-0.12 by norm_num,exp_sub,le_div_iff₀ (exp_pos _)]
  linarith only [ht,exp_one_gt_d9]

theorem anchor11_six_y (hq : 6 ≤ q) (hu : q ≤ 6.5) (hy : 0 < y) (hc : 3*y ≤ q+4.3) :
    y^2 ≤ 2*q := by
  linarith only [pow_le_pow_left₀ (by positivity) hc 2,
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hu),hq,hu]

theorem anchor11_six_secant (hq : 6 ≤ q) (hy : 3*y ≤ q+4.3) (hx : 0 < x)
    (hb : 0 < β) (hl : 0 < Λ) (hp : exp (β*p)-1 ≤ 1.16*β*x)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q)))) :
    0.86 ≤ Λ ∧ 0.88 ≤ β*q := by
  have ht : 1 ≤ 1.16*Λ := by
    apply le_of_mul_le_mul_right _ (mul_pos hb hx)
    linarith only [hx',mul_le_mul_of_nonneg_left hp hl.le]
  refine ⟨by linarith only [ht],?_⟩
  let z := β*q
  have hz : 0 < z := mul_pos hb (by linarith only [hq])
  have he : exp (-0.88) ≤ 0.415 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [anchor11_six_exp]
  by_contra! hbad
  have hh := convexOn_exp.2 (mem_univ (-0.88:ℝ)) (mem_univ (0:ℝ))
    (show 0 ≤ z*100/88 by positivity) (show 0 ≤ 1-z*100/88 by unfold z;linarith only [hbad])
    (by ring : z*100/88 + (1-z*100/88) = 1)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,
    show z*100/88*(-0.88) = -z by ring] at hh
  have hu : 0.664*z ≤ 1-exp (-z) := by
    linarith only [hh,mul_le_mul_of_nonneg_left he hz.le,hz]
  have hh' := mul_le_mul_of_nonneg_left hu hl.le
  change β*y = Λ*(1-exp (-z)) at hy'
  have hyq : y ≤ 0.5723*q := by linarith only [hy,hq]
  have hyz : β*y ≤ 0.5723*z := by
    unfold z;linarith only [mul_le_mul_of_nonneg_left hyq hb.le]
  linarith only [hy',hh',hyz,hz,mul_le_mul_of_nonneg_right ht hz.le]

theorem anchor11_six_middle (hx : 0 < x) (hp0 : 9/8*x ≤ p) (hb : 0 < β)
    (hu : q ≤ 6.5) (hz : 0.88 ≤ β*q)
    (hL : 0.86 ≤ Λ) (hh : S*x ≤ p+x^2/3)
    (hx' : β*x = Λ*(exp (β*p)-1)) : Λ*S-1 ≤ 0.23*x := by
  have hp : 0 < p := by linarith only [hx,hp0]
  have hl : 0 < Λ := by linarith only [hL]
  have h1 : Λ*(p+β*p^2/2) ≤ x := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [hx',mul_le_mul_of_nonneg_left
      (quadratic_le_exp_of_nonneg (mul_pos hb hp).le) hl.le]
  have h2 : Λ ≤ 8/9 := by
    apply le_of_mul_le_mul_right _ hx
    linarith only [h1,mul_le_mul_of_nonneg_left hp0 hl.le,
      mul_pos (mul_pos hl hb) (sq_pos_of_pos hp)]
  have h3 : 0.135 ≤ β := by
    linarith only [hz,mul_le_mul_of_nonneg_left hu hb.le]
  have h4 := mul_le_mul (mul_le_mul hL h3 (by norm_num) hl.le)
    (pow_le_pow_left₀ (by positivity) hp0 2) (sq_nonneg _) (mul_pos hl hb).le
  apply le_of_mul_le_mul_right _ hx
  linarith only [h1,mul_le_mul_of_nonneg_right h2 (sq_nonneg x),h4,
    mul_le_mul_of_nonneg_left hh hl.le,sq_nonneg x]

theorem anchor11_six_prefix (hz : 0.88 ≤ z) (hu : z ≤ 1.1)
    (hw : 2*exp (-w) ≤ 1+exp (-z)) :
    0.345+0.25*(z-0.88) ≤ w := by
  have h1 : exp (-0.88) ≤ 0.415 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [anchor11_six_exp]
  have h2 : exp (-1.1) ≤ 0.334 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [cone11_exp]
  let a := (z-0.88)*100/22
  have ha : 0 ≤ a := by unfold a;linarith only [hz]
  have ha' : 0 ≤ 1-a := by unfold a;linarith only [hu]
  have hh := convexOn_exp.2 (mem_univ (-1.1:ℝ)) (mem_univ (-0.88:ℝ))
    ha ha' (by ring : a + (1-a) = 1)
  simp only [smul_eq_mul,show a*(-1.1)+(1-a)*(-0.88) = -z by unfold a;ring] at hh
  have hr := hh.trans (add_le_add (mul_le_mul_of_nonneg_left h2 ha)
    (mul_le_mul_of_nonneg_left h1 ha'))
  unfold a at hr
  have hl : (0.7075:ℝ) ≤ exp (-0.345) :=
    le_trans (by norm_num [SharpGap.num,SharpGap.den]) (SharpGap.pade_exp _)
  have ht := mul_le_mul hl (add_one_le_exp (-(0.25*(z-0.88))))
    (by linarith only [hu]) (exp_pos _).le
  rw [←exp_add,show -0.345 + -(0.25*(z-0.88)) = -(0.345+0.25*(z-0.88)) by ring] at ht
  apply le_of_neg_le_neg
  apply exp_le_exp.mp
  linarith only [hz,hr,hw,ht]


theorem anchor11_six_low : (89:ℝ) ≤ exp 4.5 := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (exp_pos _).le
  rw [←exp_nat_mul,show (↑(2:ℕ):ℝ)*4.5 = (↑(9:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
  exact (show (89:ℝ)^2 ≤ 2.718^9 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)

theorem anchor11_six_credit (hq : 6 ≤ q) (hb : 0 < β) (hu : β ≤ 1/4)
    (hz : 0.88 ≤ β*q) (hV : 0 < V) (hS : 0 < S) (hD : 1 < Λ*S)
    (hy' : β*y = Λ*(1-exp (-(β*q))))
    (hv : y*V ≤ 5/3*q)
    (hv' : β*q ≤ 1.1 → β*y*V ≤ (11/6)*(β*q)-0.25) :
    5.2 ≤ exp ((1-β)*q)*(S*exp (β*q)/V - Λ*S) := by
  have hq' : 0 < q := by linarith only [hq]
  have he := anchor11_six_low.trans (exp_le_exp.mpr (show 4.5 ≤ (1-β)*q by
    linarith only [hq,mul_le_mul_of_nonneg_right hu hq'.le]))
  rcases le_total 1.1 (β*q) with hz'|hz'
  · have hE : (1+0.06)*(β*y*V) ≤ exp (β*q)-1 := by
      linarith only [mul_le_mul_of_nonneg_left hv hb.le,cone11_grow hz',
        mul_nonneg (sub_nonneg.mpr hz') (mul_pos hb hq').le,mul_pos hb hq']
    have hA := anchor11_half_cost (mul_pos hb hq') hV hS hD hy' (by norm_num) hE
    linarith only [mul_le_mul he hA.le (by norm_num) (exp_pos _).le]
  have ht := mul_le_mul anchor11_six_exp (add_one_le_exp (β*q-0.88))
    (by linarith only [hz]) (exp_pos _).le
  rw [←exp_add,show 0.88+(β*q-0.88)=β*q by ring] at ht
  rcases le_total 0.96 (β*q) with hh|hh
  · have hE : (1+0.06)*(β*y*V) ≤ exp (β*q)-1 := by
      linarith only [hv' hz',ht,hh]
    have hA := anchor11_half_cost (mul_pos hb hq') hV hS hD hy' (by norm_num) hE
    linarith only [mul_le_mul he hA.le (by norm_num) (exp_pos _).le]
  have hE : (1+0.034)*(β*y*V) ≤ exp (β*q)-1 := by
    linarith only [hv' hz',ht,hz]
  have hA := anchor11_half_cost (mul_pos hb hq') hV hS hD hy' (by norm_num) hE
  have he' : (154:ℝ) ≤ exp ((1-β)*q) := by
    have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show (2.718:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 5)
      (add_one_le_exp (0.04:ℝ)) (by norm_num) (by positivity)
    rw [←exp_nat_mul,←exp_add,show (↑(5:ℕ):ℝ)*1+0.04=5.04 by norm_num] at h
    exact le_trans (by linarith only [h] : (154:ℝ) ≤ exp 5.04)
      (exp_le_exp.mpr (by linarith only [hh,hq]))
  linarith only [mul_le_mul he' hA.le (by norm_num) (exp_pos _).le]
end

/-! A uniform 6 cap on the lower logarithmic mass gap. -/
section
variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

omit [NeZero n] in
theorem anchor11_six_split {x y p q β Λ : ℝ} (hu : Law u)
    (hN : (positiveSupport u).card = 3)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u) (hne : i ≠ j)
    (hx : 0 < x) (hy : 0 < y) (hcj : c j = -(x+y))
    (hb : 0 < β) (hp : 0 < p) (hD : 1 < Λ*gaussianM u c x) (hl' : 0 < Λ)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (hy' : β*y = Λ*(1-exp (-(β*q))))
    (hreg : ∀ s ∈ Ioo 0 (x+y), 0 < regMargin (gaussianM u c) β s)
    (hz : 0.88 ≤ β*q) (hu' : β*q ≤ 1.1) (h2 : y^2 ≤ 2*q) :
    β*y*gaussianM u c (x+y) ≤ (11/6)*(β*q)-0.25 := by
  let K := logGap (gaussianJ u c)
  let v := K (x+y/2) - K x
  have hv := anchor11_prefix_gaussian hu hx hy hb hp hD hl hr hy' hreg
    (show y/2 ∈ Ioo 0 y from ⟨half_pos hy, half_lt_self hy⟩) (v := v) rfl
  have hh : 2*exp (-(β*v)) ≤ 1+exp (-(β*q)) := by
    apply le_of_mul_le_mul_left _ hl'
    linarith only [hy',hv]
  have h1 := anchor11_six_prefix hz hu' hh
  have he : x+y/2+y/2 = x+y := by ring
  have hV := (tail11_first (c := c) hu hi hj hne (show 0 ≤ x+y/2 by positivity)
    (show 0 < y/2 by positivity) (by rw [he,hcj]) rfl).2
  rw [he,hN] at hV
  push_cast at hV
  unfold v K at h1
  linarith only [mul_le_mul_of_nonneg_left hV hb.le,mul_le_mul_of_nonneg_left h2 hb.le,
    congrArg (fun t => β*t) hr,h1]

variable {p q x y β A B d : ℝ}

theorem anchor11_six_cancel (hy0 : 0 < y) (hy : y ≤ 3.6) (hx : 0 < x) (hx' : x ≤ 0.125)
    (hb : 0 < β) (hu : β ≤ 1/4)
    (hp : 0 < p) (hd : 0 < d) (hd' : d ≤ 0.23*x) (hpr : p ≤ 1.16*x)
    (hA : 5.2 ≤ exp ((1-β)*q)*A)
    (hB : d/chordR (β*p) ≤ B)
    (hsecond : exp ((1-β)*q)*A + (y/x)^2*exp (-((1-β)*p))*B ≤ (1+y/x)^2*d) : False := by
  have hr : 0 < y/x := div_pos hy0 hx
  have ht := nonreg_left_small hb (by linarith only [hu]) hp hd hB
  have hprod : p*(y/x) ≤ 4.18 := by
    rw [←mul_div_assoc,div_le_iff₀ hx]
    linarith only [mul_le_mul hpr hy hy0.le (by positivity),hx]
  have hm : exp ((1-β)*q)*A ≤ (1+(y/x)*(2+4.18))*d := by
    linarith only [hsecond,mul_le_mul_of_nonneg_left ht (sq_nonneg (y/x)),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hr.le) hd.le]
  have hh := hm.trans (mul_le_mul_of_nonneg_left hd' (by positivity))
  have hid : (1+y/x*(2+4.18))*(0.23*x) = 0.23*(x+y*(2+4.18)) := by
    field_simp
    ring
  rw [hid] at hh
  linarith only [hh,hx',hy,hA]

set_option maxHeartbeats 3600000 in
theorem PriceSolution.anchor11_six (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    log (u k/u j) < 6 := by
  let p := log (u i/u k)
  let q := log (u k/u j)
  let x := -c k
  let y := c k-c j
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hne : i ≠ j := fun e => (hjk.trans hki).ne (congrArg u e.symm)
  have hik : i ≠ k := fun e => hki.ne (congrArg u e.symm)
  have hjk' : j ≠ k := fun e => hjk.ne (congrArg u e)
  have hi' := mem_positiveSupport.mpr hi
  have hj' := mem_positiveSupport.mpr hj
  obtain ⟨htop,hv⟩ := hs.curve10_final_variation quad10_closed ha hj hjk hki hm hmin
  obtain ⟨_,hwin⟩ := hs.inter11_regular_triad ha (by linarith only [hu]) hj hjk hki hm hmin
  have h65 : q ≤ 6.5 := (hs.anchor11_half ha hu hj hjk hki hm hmin).le
  have h9 : q ≤ 9 := by linarith only [h65]
  by_contra! h6
  change 6 ≤ q at h6
  have hN := hwin.1
  unfold Curve10Variation at hv
  obtain ⟨hx,hy,_,hp0,_,_,_,_,hv0,_,_,Λ,hL,hx',hy',_,hD,_,hvar,_⟩ := hv
  change 0 < x at hx
  change 0 < y at hy
  have hck : c k = -x := (neg_neg _).symm
  have hsum : x+y = -c j := by unfold x y; ring
  have hbot : c j = -(x+y) := by rw [hsum,neg_neg]
  have hl : logGap (gaussianJ u c) x = p := by
    unfold logGap
    rw [←htop,←hck,←hs.mass i hi,←hs.mass k hk]
  have hr : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q := by
    rw [logGap,logGap,←hbot,←hck,←hs.mass j hj,←hs.mass k hk,
      log_div (gaussianJ_pos hs.law c _).ne' hj.ne',
      log_div (gaussianJ_pos hs.law c _).ne' hk.ne']
    unfold q
    rw [log_div hk.ne' hj.ne']
    ring
  have hp : 0 < p := log_pos ((one_lt_div hk).mpr hki)
  have h1 : u i = u k * exp p := by
    unfold p
    rw [exp_log (div_pos hi hk),mul_div_cancel₀ _ hk.ne']
  have h3 : u j = u k * exp (-q) := by
    unfold q
    rw [exp_neg,exp_log (div_pos hk hj),inv_div,mul_div_cancel₀ _ hk.ne']
  have h2 : ∀ l ∈ middleLabels (positiveSupport u) i j, u l = u k := by
    intro l hl
    simp only [middleLabels,Finset.mem_erase] at hl
    exact hm l (mem_positiveSupport.mp hl.2.2) hl.2.1 hl.1
  have hcount : ((middleLabels (positiveSupport u) i j).card:ℝ) = 1 := by
    have hg := grouped_diagonal hi' hj' hne (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
    simp only [Finset.sum_const,nsmul_eq_mul,hN] at hg
    norm_num at hg
    linarith only [hg]
  have hn := grouped_diagonal hi' hj' hne u (u k*exp p) (u k) (u k*exp (-q)) h1 h2 h3
  rw [sum_positiveSupport hs.law,hcount,one_mul] at hn
  have hcone := cone11_mass hs.law hi hj hk hne hik hjk'
    (by unfold x y;linarith only [htop] : c i = c j+y+x)
    (by unfold y;ring : c k = c j+y)
  rw [← hs.mass j hj,h3] at hcone
  have hS := gaussianM_pos hs.law c x
  change 9/8*x ≤ p at hp0
  have hp2 : p ≤ 2 := hwin.2.1.le
  have hb : u k*exp p-u k ≤ 0.566*x := by
    have hh := inter11_pair_estimate hs.law hi hk (hs.ordered ha hk hki)
    rw [←hs.mass i hi,←hs.mass k hk,h1,htop,hck,zero_sub,neg_neg] at hh
    exact hh
  have hβ' : α-1 ≤ 0.25 := by linarith only [hu]
  have hβ4 : α-1 ≤ 1/4 := by linarith only [hu]
  have hβ0 := sub_pos.mpr ha
  have hq : 0 < q := by linarith only [h6]
  obtain ⟨hr',hstat,hc⟩ := hs.anchor11_necessary ha hu hj hjk hki hm hmin
  have hc' := anchor11_chord hβ0 hβ4 hp hq h9 hr' hstat hc
  have hsmall := anchor11_six_p h6 h65 hβ4 hp hc'
  have hx0 : x ≤ 0.125 := by linarith only [hp0,hsmall]
  obtain ⟨_,hexp⟩ := cone11_ratio hp h6
    hx hx0 hβ0 hβ' hk hn.symm hb
  have hp' := anchor11_long_pair hβ0 hexp
  have hp0' : p ≤ 2*x := hp'.trans (mul_le_mul_of_nonneg_right (by norm_num) hx.le)
  have hcut := cone11_compare (cone11_floor hp hp2 hp0'
    (by linarith only [h6] : 4 ≤ q) hk hn.symm) hcone
  obtain ⟨hL0,hz⟩ := anchor11_six_secant h6 hcut hx hβ0 hL hexp hx' hy'
  have h4 : y ≤ 3.6 := by linarith only [h65,hcut]
  have h2q := anchor11_six_y h6 h65 hy hcut
  have hvy : y*gaussianM u c (x+y) ≤ 5/3*q := by
    rw [hN] at hv0
    push_cast at hv0
    change y*gaussianM u c (x+y) ≤ q+(1-1/3)*y^2/2 at hv0
    refine hv0.trans ?_
    calc
      _ ≤ q+(1-1/3)*(2*q)/2 := by
        exact add_le_add (le_refl q) (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2q (by norm_num : (0:ℝ) ≤ 1-1/3))
          (by norm_num : (0:ℝ) ≤ 2))
      _ = _ := by ring
  have hfirst := (tail11_first (c := c) hs.law hi' (mem_positiveSupport.mpr hk) hik
    (le_refl (0:ℝ)) hx (by rw [zero_add];exact hck) (q := p) (by
      rw [zero_add,hl,logGap_zero _ (gaussianJ_pos hs.law c _),sub_zero])).2
  rw [zero_add,hN] at hfirst
  push_cast at hfirst
  have hd := anchor11_six_middle (S := gaussianM u c x) hx hp0 hβ0 h65 hz hL0 (by linarith only [hfirst]) hx'
  have hsign : ∀ s ∈ Ioo 0 (x+y), 0 < regMargin (gaussianM u c) (α-1) s := by
    rw [hsum]
    exact fun s hsi => (hs.tail11_regular ha hu hj hjk hki hm hmin).2.1 _ s
      (Ioo_subset_Icc_self hsi)
  have hsp := fun hu' => anchor11_six_split hs.law hN hi' hj' hne hx hy hbot hβ0 hp
    hD hL hl hr hy' hsign hz hu' h2q
  have hA := anchor11_six_credit h6 hβ0 hβ4 hz (gaussianM_pos hs.law c (x+y)) hS hD hy' hvy hsp
  have hB := (reg_gaussian hs.law hx hy hβ0 hp hq hl hr hx' hy' hsign).2.1
  rw [hcount,div_one] at hvar
  exact anchor11_six_cancel hy h4 hx hx0 hβ0 hβ4 hp (sub_pos.mpr hD)
    hd hp' hA hB hvar
end

end Selection
