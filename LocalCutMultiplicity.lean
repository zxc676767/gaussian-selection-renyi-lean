import LocalCutArea

/-! At every level with two distinct levels strictly below it,
the number of labels at or above it has a uniform order-dependent bound. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {α h : ℝ}

theorem localCut_power_convex (hp : Law p) (hn : 2 ≤ (positiveSupport p).card)
    (hk : 0 < p k) {β b : ℝ} (hb : 0 < β)
    (hm : 1-1/((positiveSupport p).card : ℝ) ≤ β*(gaussianM p v (-b))^2) :
    StrictConvexOn ℝ (Icc (v k) b) (fun x => gaussianJ p v x ^ β) := by
  have hJ := gaussianJ_differentiable hp v
  have hpos := gaussianJ_pos hp v
  have h₂ := gaussianJ_twice hp v
  apply strictConvexOn_of_deriv2_pos (convex_Icc _ _)
    (fun x _ => ((hJ x).hasDerivAt.rpow_const (Or.inl (hpos x).ne')).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  change 0 < deriv (deriv (fun x => gaussianJ p v x ^ β)) x
  rw [(short_power_second hpos hJ (h₂ x).hasDerivAt β).deriv]
  apply mul_pos (mul_pos hb (rpow_pos_of_pos (hpos x) _))
  have hs := pow_le_pow_left₀ (gaussianM_pos hp v (-b)).le
    (gaussianM_increasing hp v (neg_lt_neg hx.2)).le 2
  have hlt := (gaussianM_fisher (v := v) (x := x) hp hn hk hx.1.le).2.trans_le
    (hm.trans (mul_le_mul_of_nonneg_left hs hb.le))
  rw [(gaussianM_hasDerivAt hp h₂ (-x)).deriv, neg_neg] at hlt
  have he : deriv (gaussianJ p v) x = gaussianM p v (-x)*gaussianJ p v x := by
    rw [gaussianM,neg_neg,div_mul_cancel₀ _ (hpos _).ne']
  have hl := (lt_div_iff₀ (hpos x)).mp (sub_lt_comm.mp hlt)
  rw [he]
  linarith only [mul_lt_mul_of_pos_right hl (hpos x)]

theorem PriceSolution.triple_score_cut (hs : PriceSolution α h p v) (ha : 1 < α)
    (hk : 0 < p k) (hkj : p k < p j) (hji : p j < p i) :
    (α-1)*(gaussianM p v (-v i))^2 < 1-1/((positiveSupport p).card : ℝ) := by
  have hj := hk.trans hkj
  have hk' := hs.ordered ha hk hkj
  have hj' := hs.ordered ha hj hji
  have hki := (hk'.trans hj').le
  have hn : 2 ≤ (positiveSupport p).card := by
    have hne : k ≠ j := fun e => hkj.ne (congrArg p e)
    exact Finset.one_lt_card.mpr ⟨k,mem_positiveSupport.mpr hk,j,mem_positiveSupport.mpr hj,hne⟩
  by_contra! h
  have hc := localCut_power_convex (v := v) (b := v i) hs.law hn hk (sub_pos.mpr ha) h
  have hl := hc.slope_strict_mono_adjacent (left_mem_Icc.mpr hki)
    (right_mem_Icc.mpr hki) hk' hj'
  exact hl.ne' (hs.collinear ha hk hkj hji)

theorem PriceSolution.triple_mode_cut (hs : PriceSolution α h p v) (ha : 1 < α)
    (hk : 0 < p k) (hkj : p k < p j) (hji : p j < p i)
    {a : ℝ} (hm : 1-1/((positiveSupport p).card : ℝ) ≤ (α-1)*(millsL a)^2) :
    gaussianReverseSum p v (a+v i) < millsL a := by
  by_contra! h
  rw [← sub_neg_eq_add] at h
  have hb := localCut_mode_bound hs.law v (-v i) a h
  exact (not_le_of_gt (hs.triple_score_cut ha hk hkj hji))
    (hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (millsL_pos a).le hb 2)
      (sub_nonneg.mpr ha.le)))

theorem PriceSolution.triple_count_cut (hs : PriceSolution α h p v) (ha : 1 < α)
    (hk : 0 < p k) (hkj : p k < p j) (hji : p j < p i)
    {a : ℝ} (hm : 1-1/((positiveSupport p).card : ℝ) ≤ (α-1)*(millsL a)^2) :
    (((positiveSupport p).filter fun l => p i ≤ p l).card : ℝ) * gaussianOmega a < millsL a := by
  have hi := (hk.trans hkj).trans hji
  apply lt_of_le_of_lt _ (hs.triple_mode_cut ha hk hkj hji hm)
  let s := (positiveSupport p).filter fun l => p i ≤ p l
  change (s.card : ℝ)*gaussianOmega a ≤ gaussianReverseSum p v (a+v i)
  rw [← show ∑ _ ∈ s, gaussianOmega a = (s.card : ℝ) * gaussianOmega a by
    rw [Finset.sum_const,nsmul_eq_mul]]
  unfold gaussianReverseSum
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (show s ⊆ positiveSupport p from Finset.filter_subset _ _) (fun _ _ _ => (gaussianOmega_pos _).le))
  intro l hl
  have h : p i ≤ p l := (Finset.mem_filter.mp hl).2
  have hle : v i ≤ v l := by
    rcases h.eq_or_lt with e|h'
    · obtain ⟨_,_,_,hv⟩ := hs.price
      rw [(hv i hi).2,(hv l (hi.trans_eq e)).2,e]
    exact (hs.ordered ha hi h').le
  exact gaussianOmega_strictAnti.antitone (by linarith)

theorem PriceSolution.order_card_cut (hs : PriceSolution α h p v) (ha : 1 < α)
    {a : ℝ} (hm : 1-1/((positiveSupport p).card : ℝ) ≤ (α-1)*(millsL a)^2) :
    ((positiveMasses p).card : ℝ) < 2 + millsL a / gaussianOmega a := by
  have hpos := div_pos (millsL_pos a) (gaussianOmega_pos a)
  rcases le_or_gt (positiveMasses p).card 2 with hl|hl
  · have : ((positiveMasses p).card : ℝ) ≤ 2 := by exact_mod_cast hl
    linarith
  let s := positiveMasses p
  change 2 < s.card at hl
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image s (fun t => t) (Finset.card_pos.mp (by omega))
  let r := s.erase u
  have hr : r.card+1 = s.card := Finset.card_erase_add_one hu
  obtain ⟨w,hw,hmin'⟩ := Finset.exists_min_image r (fun t => t) (Finset.card_pos.mp (by omega))
  let z := r.erase w
  have hz : z.card+1 = r.card := Finset.card_erase_add_one hw
  obtain ⟨y,hy,hmin''⟩ := Finset.exists_min_image z (fun t => t) (Finset.card_pos.mp (by omega))
  obtain ⟨hwu,hw'⟩ := Finset.mem_erase.mp hw
  obtain ⟨hyw,hy'⟩ := Finset.mem_erase.mp hy
  obtain ⟨k,hk,ek⟩ := mem_positiveMasses.mp hu
  obtain ⟨j,_,ej⟩ := mem_positiveMasses.mp hw'
  obtain ⟨i,_,ei⟩ := mem_positiveMasses.mp (Finset.mem_erase.mp hy').2
  have hkj : p k < p j := by rw [ek,ej]; exact lt_of_le_of_ne (hmin w hw') hwu.symm
  have hji : p j < p i := by rw [ej,ei]; exact lt_of_le_of_ne (hmin' y hy') hyw.symm
  let S := (positiveSupport p).filter fun l => p i ≤ p l
  have hS : z ⊆ S.image p := by
    intro q hq
    obtain ⟨l,hl',el⟩ := mem_positiveMasses.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2
    exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨mem_positiveSupport.mpr hl',
      by rw [ei,el];exact hmin'' q hq⟩,el⟩
  have hz' : z.card ≤ S.card := (Finset.card_le_card hS).trans Finset.card_image_le
  have hz'' : ((positiveMasses p).card : ℝ) ≤ (S.card : ℝ) + 2 := by
    exact_mod_cast (show s.card ≤ S.card + 2 by omega)
  have ht : (S.card : ℝ) < millsL a / gaussianOmega a :=
    (lt_div_iff₀ (gaussianOmega_pos _)).mpr (hs.triple_count_cut ha hk hkj hji hm)
  linarith

theorem PriceSolution.order_card_explicit (hs : PriceSolution α h p v) (ha : 1 < α) :
    let a := √(1/(α-1))
    ((positiveMasses p).card : ℝ) < 3 + a / gaussianOmega a := by
  let a := √(1/(α-1))
  have hp := sub_pos.mpr ha
  have ha' : 0 ≤ a := sqrt_nonneg _
  have he : (α-1)*a^2 = 1 := by
    rw [show a^2 = 1/(α-1) from sq_sqrt (by positivity)]
    field_simp
  have hm : 1-1/((positiveSupport p).card : ℝ) ≤ (α-1)*(millsL a)^2 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha'
      (show a ≤ millsL a from le_add_of_nonneg_right (gaussianOmega_pos _).le) 2) hp.le
    rw [he] at h
    exact (sub_le_self _ (by positivity)).trans h
  have ht := hs.order_card_cut ha hm
  rw [millsL,add_div,div_self (gaussianOmega_pos _).ne'] at ht
  change ((positiveMasses p).card : ℝ) < 3 + a / gaussianOmega a
  linarith

/-- This cut has no unknown contact location and no integral inputs. -/
theorem PriceSolution.large_mass_cut (hs : PriceSolution α h p v) (ha : 1 < α)
    {a : ℝ} (hr : millsL a ≤ gaussianReverseSum p v a) :
    let β := α-1
    ((positiveMasses p).filter fun q =>
      297/1000 ≤ q * (millsL a)^3 * (1-β) * (1-2*β)).card ≤ 3 := by
  dsimp only
  rcases le_or_gt (positiveMasses p).card 3 with h3|h4
  · exact (Finset.card_filter_le _ _).trans h3
  obtain ⟨hb,b,t,ht,_,_,hi,_,_,_,_,_,_,_,_,hJ,hU,hK⟩ := hs.four_cut ha h4
  refine le_trans (Finset.card_le_card ?_) (hi t (Ioo_subset_Icc_self ht)).1
  intro q hq
  obtain ⟨hm,hq'⟩ := Finset.mem_filter.mp hq
  refine Finset.mem_filter.mpr ⟨hm,?_⟩
  have hL := localCut_mode_bound hs.law v 0 a (by simpa only [sub_zero] using hr)
  have hLt := hL.trans (gaussianM_increasing hs.law v ht.1).le
  by_contra! h
  have h1 : 0 ≤ 1-(α-1) := by linarith
  have h2 : 0 ≤ 1-2*(α-1) := by linarith
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul h.le (pow_le_pow_left₀ (millsL_pos a).le hLt 3)
      (pow_pos (millsL_pos a) _).le (gaussianJ_pos hs.law v (-t)).le) h1) h2
  exact (not_lt_of_ge (hq'.trans (h3.trans hJ))) (hU.trans_le hK)

end Selection
