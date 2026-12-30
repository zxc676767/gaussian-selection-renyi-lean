import EdgeRatio

/-! A direct exclusion valid outside an exponentially narrow strip at
the first endpoint when the second logarithmic gap is large. -/
noncomputable section
open Real Set
namespace Selection

theorem edge_exp_second {z : ℝ} (hz : 2 ≤ z) :
    1 + 3.14*z ≤ exp z := by
  have h : 7.3 ≤ exp 2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
      (show (2.71:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 2
    rw [← exp_nat_mul] at hh
    norm_num at hh
    linarith only [hh]
  have hh := mul_le_mul h (add_one_le_exp (z-2)) (by linarith) (exp_pos _).le
  rw [← exp_add,add_sub_cancel] at hh
  linarith only [hh,hz]

theorem edge_exp_tail {q : ℝ} (hq : 16 ≤ q) :
    1600*q^3 ≤ exp q := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show (2.7:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 16
  rw [← exp_nat_mul] at h
  norm_num at h
  have h0 : 1600*(16:ℝ)^3 ≤ exp 16 := by linarith only [h]
  have h1 : q/16 ≤ exp ((q-16)/3) := by linarith [add_one_le_exp ((q-16)/3)]
  have hh := mul_le_mul h0 (pow_le_pow_left₀ (show 0 ≤ q/16 by linarith) h1 3)
    (by positivity) (exp_pos _).le
  rw [← exp_nat_mul,← exp_add] at hh
  push_cast at hh
  rw [show (16:ℝ)+3*((q-16)/3) = q by ring] at hh
  linarith only [hh]

theorem edge_tail_window {β q y V x m : ℝ} (hβ : 0.1 ≤ β) (hβ' : β ≤ 1/4)
    (hq : 16 ≤ q) (hx : 0 < x) (hm : 1 ≤ m)
    (hV : y*V ≤ 7*q/3 ∨ (20 ≤ q ∧ y*V ≤ 3*q))
    (hy : y^2 ≤ 4*q) (hw : 250*q^2 ≤ x^2*exp q) :
    edgePass β q (y/x) m y V := by
  have hq0 : 0 < q := by linarith
  have hb : 0 < β := by linarith only [hβ]
  have hz := mul_le_mul_of_nonneg_right hβ hq0.le
  have hz' := mul_le_mul_of_nonneg_right hβ' hq0.le
  let z := β*q
  let A := 0.035 * exp z / q
  have hak : A*q = 0.035 * exp z := div_mul_cancel₀ _ hq0.ne'
  have ha : 0 < A := by unfold A; positivity
  refine ⟨1,A,Or.inr rfl,?_,?_⟩
  · rw [mul_assoc, mul_assoc]
    have hv : β*(y*V) ≤ 3/4*q := by
      rcases hV with h|h
      · linarith only [mul_le_mul_of_nonneg_left h hb.le,hz',hq]
      linarith only [mul_le_mul_of_nonneg_left h.2 hb.le,hz']
    have hbnd : A*(β*(y*V)) ≤ 0.02625*exp (β*q) := by
      unfold z at hak
      linarith only [mul_le_mul_of_nonneg_left hv ha.le,hak]
    rcases hV with h|h
    · have hu := profile_single_exp (by linarith : 1.59 ≤ β*q)
      linarith only [hbnd, mul_le_mul_of_nonneg_left h hb.le,hu,hz,hq]
    have hu := edge_exp_second (by linarith [h.1] : 2 ≤ β*q)
    linarith only [hbnd,mul_le_mul_of_nonneg_left h.2 hb.le,hu,hz,h.1]
  have he : exp ((1-β)*q)*A = 0.035 * (exp q / q) := by
    unfold A z
    rw [← mul_div_assoc,mul_left_comm,← exp_add,show (1-β)*q+β*q=q by ring,mul_div_assoc]
  rw [he, mul_one]
  have hsub : (1+y/x)^2/m ≤ (1+y/x)^2 := by
    simpa only [div_one] using div_le_div_of_nonneg_left (sq_nonneg (1+y/x)) zero_lt_one hm
  have hlarge : 1600*q^2 ≤ exp q / q := by
    rw [le_div_iff₀ hq0]
    linarith only [edge_exp_tail hq]
  have hratio : 250*q*(y/x)^2 ≤ 4*exp q := by
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hx)]
    linarith only [hw,mul_le_mul_of_nonneg_left hy hq0.le]
  have hr : 250*(y/x)^2 ≤ 4*(exp q / q) := by
    rw [← mul_div_assoc, le_div_iff₀ hq0]
    linarith only [hratio]
  linarith only [sq_nonneg (y/x-10),hr,hlarge,hsub,
    pow_le_pow_left₀ (by norm_num) hq 2]

variable {n : ℕ} {u c : Fin n → ℝ} {α h T η : ℝ}
  {i j : Fin n} {b p q x y : ℝ}

theorem edge_moments (hu : Law u) (hi : i ∈ positiveSupport u)
    (hj : j ∈ positiveSupport u) (hne : i ≠ j)
    (hx : 0 < x) (hy : 0 < y) (hcj : c j = -(x+y))
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q) :
    y*gaussianM u c x ≤ q ∧ y*gaussianM u c (x+y) ≤ q +
      (1-1/((positiveSupport u).card : ℝ))*y^2/2 := by
  let K := logGap (gaussianJ u c)
  let M := gaussianM u c
  let C := 1-1/((positiveSupport u).card : ℝ)
  have hd : ∀ s, HasDerivAt K (M s) s := gaussianLogGap_deriv hu c
  have hxy := lt_add_of_pos_right x hy
  have hcv : ConvexOn ℝ univ K :=
    MonotoneOn.convexOn_of_deriv
      (convex_univ) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (by intro t ht s hs h; rw [(hd t).deriv,(hd s).deriv]; exact (gaussianM_increasing hu c).monotone h)
  have hS := hcv.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) hxy (hd x)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hS
  have hF (s : ℝ) : HasDerivAt (fun t => K t - C*t^2/2) (M s-C*s) s := by
    convert (hd s).sub ((((hasDerivAt_id' s).pow 2).const_mul C).div_const 2) using 1
    ring
  have hD (s : ℝ) : HasDerivAt (fun t => M t-C*t) (deriv M s-C) s := by
    simpa only [mul_one] using
      (((gaussianM_smooth hu c).1 s).hasDerivAt.sub ((hasDerivAt_id' s).const_mul C))
  have hcc : ConcaveOn ℝ (Icc 0 (x+y)) (fun t => K t - C*t^2/2) := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (fun t _ => (hF t).hasDerivWithinAt) (fun t _ => (hD t).hasDerivWithinAt)
    intro t ht
    exact sub_nonpos.mpr (profile_fisher_cap hu hi hj hne hcj t (interior_subset ht)).le
  have hV := hcc.le_slope_of_hasDerivAt ⟨hx.le,hxy.le⟩
    ⟨(hx.trans hxy).le,le_rfl⟩ hxy (hF _)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hV
  change K (x+y) - K x = q at hr
  change y*M x ≤ q ∧ y*M (x+y) ≤ q+C*y^2/2
  exact ⟨by linarith only [hr,hS],by linarith only [hr,hV]⟩

theorem edge_narrow {q x : ℝ} (hq : 16 ≤ q) (h : x^2*exp q < 250*q^2) :
    x < 0.1 := by
  by_contra! hx
  have h0 : 0 < q := by linarith
  have h1 : 0.01*exp q ≤ x^2*exp q := by
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    nlinarith
  linarith only [h,h1,edge_exp_tail hq,
    mul_le_mul_of_nonneg_right hq (sq_nonneg q),sq_nonneg q]

theorem PriceSolution.edge_strip [NeZero n] (hs : PriceSolution α h u c)
    (hal : 1.1 ≤ α) (ha' : α-1 ≤ 1/4)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1)) (hT : 0 < T)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hm : 0 < (middleLabels (positiveSupport u) i j).card)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q))
    (hM : 5 ≤ gaussianM u c (x+y))
    (hgap : 2 ≤ (middleLabels (positiveSupport u) i j).card → 3.75 ≤ x+y)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    10.5 < q ∧
    ((middleLabels (positiveSupport u) i j).card = 1 →
      16 < q ∧ x^2*exp q < 250*q^2 ∧ x < 0.1) ∧
    (20 ≤ q → x^2*exp q < 250*q^2 ∧ x < 0.1) := by
  have ha : 1 < α := by linarith
  have hβ : 0.1 ≤ α-1 := by linarith
  have hne : i ≠ j := by intro e; subst j; linarith
  have hij : u i ≠ u j := by
    rw [h1,h3]
    exact (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith : -q < p)) hb).ne'
  obtain ⟨_,hr,hU,hS,hV⟩ :=
    profile_labels hs hi hj hne hm hb hc hc0 hc1 hc2 h1 h2 h3
  obtain ⟨hsq,hvq⟩ := edge_moments hs.law hi hj hne hx hy hc2 hr
  let Λ := T*(α-1)*b^(α-1)
  have hΛ : 0 < Λ := mul_pos (mul_pos hT (sub_pos.mpr ha)) (rpow_pos_of_pos hb _)
  have hbot := hc j hj
  rw [hc2,h3,endpoint_power hb,mul_neg] at hbot
  have hy' : (α-1)*y = Λ*(1 - exp (-((α-1)*q))) := by
    unfold Λ
    linarith only [congrArg ((α-1)*·) hbot,congrArg ((α-1)*·) hc1]
  have htang : c i*(y/x) - (η + T*b^(α-1))*(1+y/x) + c j = 0 := by
    rw [hc0,hc1,hc2]
    field_simp
    ring
  let m := ((middleLabels (positiveSupport u) i j).card : ℝ)
  have hm1 : 1 ≤ m := by
    unfold m
    exact_mod_cast (show 1 ≤ (middleLabels (positiveSupport u) i j).card by omega)
  have hm0 : 0 < m := by linarith only [hm1]
  have hfail : ¬edgePass (α-1) q (y/x) m y (gaussianM u c (x+y)) := by
    intro hpass
    have hlt := edge_pass_defect hβ ha' hp hy hq (gaussianM_pos hs.law c x)
      (gaussianM_pos hs.law c 0) (gaussianM_pos hs.law c (x+y))
      hΛ hm0 hsq hy' hpass
    exact (not_le_of_gt hlt) (hs.tangent_defects ha hmin hc hi hj hne rfl hb
      (gaussianM_pos hs.law c x) (gaussianM_pos hs.law c 0) (gaussianM_pos hs.law c (x+y))
      hm0 hT hij htang ⟨h1,hU⟩ hS ⟨h3,hV⟩)
  have hquad := score_gap_quadratic hs hx hy hr
  have hgen : y*gaussianM u c (x+y) ≤ q+y^2/2 := by
    linarith only [hvq,mul_nonneg
      (show 0 ≤ 1/((positiveSupport u).card : ℝ) by positivity) (sq_nonneg y)]
  have htail (hl : 20 ≤ q) : x^2*exp q < 250*q^2 ∧ x < 0.1 := by
    have ht : x^2*exp q < 250*q^2 := by
      by_contra! hbad
      exact hfail (edge_tail_window hβ ha' (by linarith) hx hm1
        (Or.inr ⟨hl,by linarith only [hgen,hquad]⟩) hquad hbad)
    exact ⟨ht,edge_narrow (by linarith) ht⟩
  by_cases hN : (middleLabels (positiveSupport u) i j).card = 1
  · have hn : (positiveSupport u).card = 3 := by
      have hg := grouped_diagonal hi hj hne (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
      simp only [Finset.sum_const,nsmul_eq_mul,hN] at hg
      norm_num at hg
      exact_mod_cast (show ((positiveSupport u).card : ℝ) = 3 by linarith)
    have hq1 := hs.profile_single_long hc hi hj hN hn hb hq hx hy hc0 hc1 hc2 h1 h2 h3 hM hal
    have hv : y*gaussianM u c (x+y) ≤ q+y^2/3 := by
      rw [hn] at hvq
      norm_num at hvq
      linarith only [hvq]
    have hq16 : 16 < q := by
      by_contra! hu
      obtain ⟨_,_,_,hv0⟩ := hs.price
      have h0 := triad_score_cap hs.law hn (v := c) (fun k hk => (hv0 k hk).1)
      obtain ⟨hg,hy1,hy2⟩ := triad_geometry hs.law hn (mem_positiveSupport.mp hj) hx hy hc2 h0 hM hr hu
      exact hfail (edge_single_window hβ ha' hq1.le hx hy hg hm1 hv hy1 hy2)
    have ht : x^2*exp q < 250*q^2 := by
      by_contra! hbad
      exact hfail (edge_tail_window hβ ha' hq16.le hx hm1
        (Or.inl (by linarith only [hv,hquad])) hquad hbad)
    exact ⟨by linarith only [hq16],fun _ => ⟨hq16,ht,edge_narrow hq16.le ht⟩,htail⟩
  have hm2 : 2 ≤ (middleLabels (positiveSupport u) i j).card := by omega
  have hq1 : 1 < q := lt_of_not_ge fun hu =>
    hs.profile_tiny_exclusion hal ha' hc hT hi hj hm2 hb hp hq hx hy hc0 hc1 hc2 h1 h2 h3
      hM (hgap hm2) hu hmin
  refine ⟨?_,fun h => (hN h).elim,htail⟩
  by_contra! hu
  obtain ⟨hy1,hy2⟩ := Profiles.scoreGapSmall hx hy (gaussianLogGap_deriv hs.law c)
    (gaussianM_pos hs.law c) (gaussianM_difference hs.law c) hM hr hu
  have hm' : 2 ≤ m := by unfold m; exact_mod_cast hm2
  exact hfail (edge_many_window hβ ha' hq1.le hu hx hy (hgap hm2) hm' hgen hy1 hy2)

end Selection
