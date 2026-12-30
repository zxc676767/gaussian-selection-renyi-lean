import NearCurvature

/-! An endpoint score bound by a quadratic tilt of the normal density.
This yields a logarithmic order window, uniformly on each finite face. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem near_endpoint_majorant {N : ℝ} (hN : 0 < N) {F m : ℝ} (t : ℝ)
    (hp : 0 ≤ F) (hd : F ≤ N * gaussianPDFReal 0 1 t) :
    (3/4*m) * (F*millsL t) + (1-3/8*(m^2+2)-log (2*N))*F ≤
      gaussianPDFReal 0 1 (t/2) / 2 := by
  have hL : (millsL t)^2 ≤ t^2 + 2 := by
    have hv := millsV_pos t
    unfold millsV millsL at hv
    unfold millsL
    linarith only [hv,sq_nonneg (gaussianOmega t)]
  have he : F*(3*t^2/8 - log (2*N) + 1) ≤ gaussianPDFReal 0 1 (t/2) / 2 := by
    apply (mul_le_mul_of_nonneg_left (add_one_le_exp (3*t^2/8-log (2*N))) hp).trans
    apply (mul_le_mul_of_nonneg_right hd (exp_pos _).le).trans_eq
    rw [strong_pdf_id,strong_pdf_id,exp_sub,exp_log (by positivity : 0 < 2*N)]
    have h : exp (-(t^2)/2) * exp (3*t^2/8) = exp (-((t/2)^2)/2) := by
      rw [← exp_add]
      ring_nf
    rw [← h]
    field_simp
    ring
  linarith only [he,mul_le_mul_of_nonneg_left hL hp,
    mul_nonneg hp (sq_nonneg (m-millsL t))]

theorem PriceSolution.near_endpoint (hs : PriceSolution α h p v) :
    (gaussianM p v 0)^2 ≤ 2 + (8/3)*log (2*((positiveSupport p).card : ℝ)) := by
  let N : ℝ := (positiveSupport p).card
  let m := gaussianM p v 0
  let F := nearDensity p v 0
  have hN : 0 < N := by unfold N; exact_mod_cast support_pos hs.law
  obtain ⟨i,hi,he⟩ := hs.top
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hJ : 1 ≤ N * gaussianJ p v 0 := by
    have h : (∑ j ∈ positiveSupport p, p j) ≤ ∑ _ ∈ positiveSupport p, gaussianJ p v 0 := by
      apply Finset.sum_le_sum
      intro j hj
      have h' := mem_positiveSupport.mp hj
      exact (hs.mass j h').trans_le ((gaussianJ_strictMono hs.law v).monotone (hv j h').1)
    rw [sum_positiveSupport hs.law,Finset.sum_const,nsmul_eq_mul] at h
    exact h
  have hF (t : ℝ) : 0 ≤ F t ∧ F t ≤ N * gaussianPDFReal 0 1 t := by
    have hu := gaussianK_le hi v t
    rw [he,sub_zero] at hu
    unfold F nearDensity
    rw [sub_zero,neg_zero]
    have hp := gaussianJ_pos hs.law v 0
    refine ⟨(div_pos (mul_pos (long_K_pos _ _ _) (gaussianOmega_pos _)) hp).le,?_⟩
    rw [div_le_iff₀ hp,← gaussianPhi_mul_omega]
    exact (mul_le_mul_of_nonneg_right hu (gaussianOmega_pos t).le).trans
      (by linarith only [mul_le_mul_of_nonneg_left hJ (mul_pos (gaussianPhi_pos t)
          (gaussianOmega_pos t)).le])
  have hd : (∫ t : ℝ, gaussianPDFReal 0 1 (t/2) / 2) = 1 := by
    have h : (∫ t : ℝ, gaussianPDFReal 0 1 t) = 1 := by
      simpa using (integral_stdGaussian_density (fun _ => 1)).symm
    rw [integral_div,Measure.integral_comp_div,h,smul_eq_mul]
    norm_num
  have hh := Integrable.of_integral_ne_zero (hd.trans_ne one_ne_zero)
  obtain ⟨h0,e0⟩ := near_mass hs.law v 0
  obtain ⟨h1,e1⟩ := near_first hs.law v 0
  let C := 1-3/8*(m^2+2)-log (2*N)
  have h := integral_mono ((h1.const_mul (3/4*m)).add'' (h0.const_mul C)) hh
    (fun t => near_endpoint_majorant hN (m := m) t (hF t).1 (hF t).2)
  rw [hd,integral_add (h1.const_mul (3/4*m)) (h0.const_mul C),
    integral_mul_left,integral_mul_left,e0,e1] at h
  unfold C m N at h
  linarith only [h]

theorem near_log_contact {β m t : ℝ} (hb : 0 < β) (hm : 0 < m)
    (ht : 0 < t) (htm : t < m) (hu : β*m^2 < 1) :
    (69/100)*t*m < log (1+β*t*m)/β := by
  have hpos := mul_pos ht hm
  have hle : β < 1/(t*m) := by
    rw [lt_div_iff₀ hpos]
    linarith only [hu,mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right htm hm) hb]
  have h := threshold_strictAnti hpos (show β ∈ Ioi 0 from hb)
    (show 1/(t*m) ∈ Ioi 0 from (show 0 < 1/(t*m) by positivity)) hle
  dsimp only at h
  rw [one_div,inv_mul_cancel₀ hpos.ne',one_add_one_eq_two,div_inv_eq_mul,← mul_assoc β t m] at h
  linarith only [h,mul_lt_mul_of_pos_right
    (show (69:ℝ)/100 < log 2 by linarith [log_two_gt_d9]) hpos]

theorem PriceSolution.three_of_near_order (hs : PriceSolution α h p v)
    (ha : 1 < α) (hb : α ≤ 1+1/250) (hu : (α-1)*(gaussianM p v 0)^2 ≤ 1/250) :
    (positiveMasses p).card ≤ 3 := by
  by_contra! h4
  obtain ⟨_,_,t,ht,_,_,_,_,_,hr,hc,hg,hw,_⟩ := hs.four_cut ha h4
  have hlow := (hs.near_curvature ht.1.le).trans_eq hc
  have hpos := sub_pos.mpr ha
  have hm := gaussianM_pos hs.law v t
  have hm0 := gaussianM_pos hs.law v 0
  have hmt : 5 ≤ gaussianM p v t := by
    by_contra! h
    have hsq : (gaussianM p v t)^2 < 25 := by nlinarith
    linarith only [hlow,hsq,mul_le_mul_of_nonneg_right
      (show α-1 ≤ 1/250 by linarith) (sq_nonneg (gaussianM p v t))]
  have hx := hr.resolve_left (fun h => not_lt_of_ge hmt h.1)
  have htm : t < gaussianM p v t := by linarith
  have hlog := near_log_contact hpos hm ht.1 htm
    (hc.symm.trans_lt (gaussianM_deriv_lt_one hs.law v t))
  have hgap : 0 < t*gaussianM p v t - logGap (gaussianJ p v) t := by
    apply pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg _) hw)
    have hn : (1:ℝ) ≤ (positiveSupport p).card := by
      exact_mod_cast (show 1 ≤ (positiveSupport p).card from support_pos hs.law)
    have hle := one_div_le_one_div_of_le zero_lt_one hn
    linarith only [hle]
  have hd := mul_le_mul_of_nonneg_right
    (show 2*(1-1/((positiveSupport p).card:ℝ)) ≤ 2 by
      linarith only [show (0:ℝ) ≤ 1/((positiveSupport p).card:ℝ) by positivity]) hgap.le
  have he : gaussianM p v t < 5 * gaussianM p v 0 := by
    by_contra! h
    have hs' := pow_le_pow_left₀ (show 0 ≤ 4/5 * gaussianM p v t by positivity)
      (show 4/5 * gaussianM p v t ≤ gaussianM p v t - gaussianM p v 0 by linarith only [h]) 2
    linarith only [hs',hw,hd,hlog,hg,mul_lt_mul_of_pos_right htm hm,sq_nonneg (gaussianM p v t)]
  have hsq := pow_lt_pow_left₀ he hm.le (by decide : 2 ≠ (0:ℕ))
  linarith only [hlow,hu,mul_lt_mul_of_pos_left hsq hpos]

theorem PriceSolution.three_near_log (hs : PriceSolution α h p v)
    (ha : 1 < α)
    (hu : (α-1)*(2 + (8/3)*log (2*((positiveSupport p).card : ℝ))) ≤ 1/250) :
    (positiveMasses p).card ≤ 3 := by
  have hn : (1:ℝ) ≤ (positiveSupport p).card := by
    exact_mod_cast (show 1 ≤ (positiveSupport p).card from support_pos hs.law)
  have hl := log_nonneg (show 1 ≤ 2*((positiveSupport p).card:ℝ) by linarith)
  exact hs.three_of_near_order ha (by linarith only [hu,ha,mul_nonneg (sub_pos.mpr ha).le hl])
    ((mul_le_mul_of_nonneg_left hs.near_endpoint (sub_pos.mpr ha).le).trans hu)


/- The score at an alleged contact is bounded by a label count as well. -/

theorem near_pdf_product (t : ℝ) : t * gaussianPDFReal 0 1 t ≤ 1/4 := by
  have h0 := strong_omega_zero.2
  have hE : (1.6:ℝ) ≤ exp (1/2) := by
    have h := exp_one_gt_d9
    have h1 : exp (1/2)^2 = exp 1 := by rw [sq,← exp_add];norm_num
    nlinarith [exp_pos (1/2)]
  have h := mul_le_mul_of_nonneg_left
    (show t ≤ exp (t^2/2-1/2) by linarith only [sq_nonneg (t-1),add_one_le_exp (t^2/2-1/2)])
    (gaussianOmega_pos 0).le
  rw [strong_pdf_id,neg_div,exp_neg,← mul_assoc,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _)]
  have hh := mul_le_mul_of_nonneg_right
    (show gaussianOmega 0 ≤ exp (1/2)/2 by linarith only [h0,hE]) (exp_pos (t^2/2-1/2)).le
  rw [div_mul_eq_mul_div,← exp_add,show 1/2 + (t^2/2-1/2) = t^2/2 by ring] at hh
  linarith only [h,hh]

theorem near_omega_product {t : ℝ} (ht : 0 ≤ t) :
    t * gaussianOmega t ≤ 1/3 := by
  have hd (x : ℝ) := (gaussianPhi_deriv x).sub ((hasDerivAt_id' x).mul (standardPDF_deriv x))
  have hm : Monotone (fun x => gaussianPhi x - x * gaussianPDFReal 0 1 x) := by
    apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv,← gaussianPhi_mul_omega]
    linarith only [mul_nonneg (sq_nonneg x) (mul_pos (gaussianPhi_pos x) (gaussianOmega_pos x)).le]
  have h : gaussianPhi 0 - 0 * gaussianPDFReal 0 1 0 ≤
      gaussianPhi t - t * gaussianPDFReal 0 1 t := hm ht
  rw [short_phi_zero] at h
  apply le_of_mul_le_mul_left _ (gaussianPhi_pos t)
  rw [mul_left_comm,gaussianPhi_mul_omega]
  linarith only [h,near_pdf_product t]

variable {x m : ℝ}

theorem near_card_point (hv : ∀ i, 0 < p i → v i ≤ 0) (hm : 5 ≤ m)
    (hx : 5/4 ≤ m-x) (t : ℝ) :
    gaussianReverseSum p v t * (millsL (t+x)-(m-1)) ≤ ((positiveSupport p).card : ℝ)/3 := by
  have hh (i : Fin n) (hi : i ∈ positiveSupport p) :
      gaussianOmega (t-v i) * (millsL (t+x)-(m-1)) ≤ 1/3 := by
    rcases le_or_gt (millsL (t+x)) (m-1) with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (gaussianOmega_pos _).le (sub_nonpos.mpr h)).trans
        (by norm_num)
    have he := millsV_pos (t+x)
    unfold millsV at he
    have hw : gaussianOmega (t+x) ≤ 1/4 := by
      linarith only [he,mul_le_mul_of_nonneg_right
        (show 4 ≤ millsL (t+x) by linarith only [h,hm]) (gaussianOmega_pos (t+x)).le]
    have hu : millsL (t+x) - (m-1) ≤ t-v i := by
      unfold millsL
      linarith only [hw,hx,hv i (mem_positiveSupport.mp hi)]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hu (gaussianOmega_pos _).le).trans
      (near_omega_product ((sub_pos.mpr h).le.trans hu))
  unfold gaussianReverseSum
  rw [Finset.sum_mul]
  have hu := Finset.sum_le_sum hh
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  linarith only [hu]


def nearRK (p v : Fin n → ℝ) (t : ℝ) := gaussianK p v t * gaussianReverseSum p v t

theorem nearRK_identity (hp : Law p) (v : Fin n → ℝ) :
    deriv (gaussianJ p v) = momentZoneJ (nearRK p v) := by
  ext y
  rw [gaussianJ_deriv_sum hp v y,momentZoneJ]
  apply integral_congr_ae
  filter_upwards with t
  exact mul_right_comm _ _ _

theorem nearRK_kernel (hp : Law p) (v : Fin n → ℝ) : MomentZoneKernel (nearRK p v) := by
  have h1 := continuous_iff_continuousAt.mpr fun t => (fisher_K_deriv p v t).continuousAt
  refine ⟨(h1.mul (reverse_continuous p v)).measurable,fun t => mul_pos (long_K_pos _ _ _) ?_,?_⟩
  · exact Finset.sum_pos (fun _ _ => gaussianOmega_pos _) (Finset.card_pos.mp (support_pos hp))
  intro y
  have h := gaussianJ_deriv_pos hp v y
  rw [nearRK_identity hp] at h
  exact Integrable.of_integral_ne_zero h.ne'

theorem near_card_score (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hm : 5 ≤ gaussianM p v x) (hx : 5/4 ≤ gaussianM p v x-x) :
    gaussianM p v x < 1 + ((positiveSupport p).card : ℝ)/3 := by
  let m := gaussianM p v x
  let N : ℝ := (positiveSupport p).card
  let J := gaussianJ p v
  have hj := gaussianJ_pos hp v (-x)
  have e : deriv J (-x) = m*J (-x) := (div_mul_cancel₀ _ hj.ne').symm
  have hp' := nearRK_kernel hp v
  obtain ⟨hi,hd⟩ := momentZone_first hp' (-x)
  have hh := hp'.2.2 (-x)
  have hlo := gaussianJ_kernel_integrable hp v (-x)
  have h := integral_mono (hi.sub' (hh.mul_const (m-1))) (hlo.mul_const (N/3)) (by
    intro t
    have hp0 := gaussianJ_kernel_pos p v (-x) t
    unfold nearRK
    simp only [sub_neg_eq_add] at hp0 ⊢
    change gaussianK p v t * gaussianReverseSum p v t *
      (gaussianOmega (t+x) * millsL (t+x)) -
      gaussianK p v t * gaussianReverseSum p v t * gaussianOmega (t+x) * (m-1) ≤
        gaussianK p v t * gaussianOmega (t+x) * (N/3)
    unfold m N
    linarith only [mul_le_mul_of_nonneg_left (near_card_point hv hm hx t) hp0.le])
  rw [integral_sub hi (hh.mul_const (m-1)), integral_mul_right,integral_mul_right,← hd.deriv] at h
  change deriv (momentZoneJ (nearRK p v)) (-x) - momentZoneJ (nearRK p v) (-x)*(m-1) ≤
    J (-x) * (N/3) at h
  rw [← nearRK_identity hp] at h
  change deriv (deriv J) (-x) - deriv J (-x)*(m-1) ≤ J (-x) * (N/3) at h
  rw [e] at h
  have hc := gaussianM_deriv_lt_one hp v x
  rw [nearSecond_eq hp,nearSecond,sub_lt_comm,lt_div_iff₀ hj] at hc
  change (m^2-1)*J (-x) < deriv (deriv J) (-x) at hc
  change m < 1 + N/3
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ J (-x) from hj.le)
  linarith only [h,hc]



/-- A fully explicit order interval for each face. For up to twelve
labels its right endpoint is 1.004. -/
theorem PriceSolution.three_of_near_card (hs : PriceSolution α h p v)
    (ha : 1 < α) (hb : α ≤ 1+1/250)
    (hn : (α-1)*(1+((positiveSupport p).card : ℝ)/3)^2 ≤ 1/10) :
    (positiveMasses p).card ≤ 3 := by
  by_contra! h4
  obtain ⟨t,_,hm,hx,hl,_⟩ := hs.near_order ha hb h4
  obtain ⟨_,_,_,hv⟩ := hs.price
  have h := near_card_score hs.law (fun i hi => (hv i hi).1) hm hx.le
  have hsq := pow_lt_pow_left₀ h (gaussianM_pos hs.law v t).le (by decide : 2 ≠ (0:ℕ))
  exact (not_lt_of_ge (hn.trans hl)) (mul_lt_mul_of_pos_left hsq (sub_pos.mpr ha))

theorem PriceSolution.three_near_twelve (hs : PriceSolution α h p v)
    (ha : 1 < α) (hb : α ≤ 1+1/250) (hn : (positiveSupport p).card ≤ 12) :
    (positiveMasses p).card ≤ 3 := by
  have h : ((positiveSupport p).card : ℝ) ≤ 12 := by exact_mod_cast hn
  apply hs.three_of_near_card ha hb
  have h' := pow_le_pow_left₀ (by positivity)
    (show 1+((positiveSupport p).card : ℝ)/3 ≤ 5 by linarith) 2
  exact (mul_le_mul (show α-1 ≤ 1/250 by linarith) h' (sq_nonneg _) (by norm_num)).trans
    (by norm_num)

end Selection
