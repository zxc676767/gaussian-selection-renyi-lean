import Run18PolyBound

/-! Apply the joint gap estimate to an exceptional maximizing law. -/
noncomputable section
open Real SharpGap Set Finset Filter
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {a h : ℝ} {i j k : Fin n}

theorem PriceSolution.poly18_gap (hs : PriceSolution a h p v) (ha : 1 < a) (htop : a ≤ 1.23)
    (hk : 0 < p k) (hkj : p k ≤ p j) (hji : p j ≤ p i) (hki : p k < p i) (hne : i ≠ j)
    (hx : divided (scorePower p v a) (v i) (v j) ≤ divided (scorePower p v a) (v j) (v k)) :
    gaussianM p v (-v k) < poly18Radius (a-1) := by
  let J := gaussianJ p v
  let U := secRate J (v i) (v j)
  let V := secRate J (v j) (v k)
  let S := gaussianM p v (-v j)
  have hj := hk.trans_le hkj
  have hd := hs.rank_le ha hj hji
  have he := hs.rank_le ha hk hkj
  have hb := sub_pos.mpr ha
  have hu : peak18Floor ≤ U := (peak18_odds (sub_nonneg.mpr hd)).trans
    (actual_rate_lower hs.law (hk.trans hki) hj hne hd)
  have h1 : S ≤ U+(v i-v j)/2 := by
    simpa only [S,U,J,gaussianM,neg_neg] using (secRate_bounds hs.law v hd).1
  have h2 : (v i-v j)/4 ≤ U := (hs.rank_rate (hk.trans hki) hd).1
  have h3 : V ≤ S+(v j-v k)/2 := by
    simpa only [S,V,J,gaussianM,neg_neg] using (secRate_bounds hs.law v he).2
  have hL := gaussianJ_differentiable hs.law v
  have hpos := gaussianJ_pos hs.law v
  unfold scorePower at hx
  rw [rise_divided hL hpos hd,fall_divided hL hpos he] at hx
  have hle : rise (v i-v j) ((a-1)*U) ≤ fall (v j-v k) ((a-1)*V) :=
    le_of_mul_le_mul_left hx (rpow_pos_of_pos (hpos _) _)
  have h0 := hs.ordered ha hk hki
  have hf := poly18_bound (sub_nonneg.mpr hd) (sub_nonneg.mpr he)
    (by linarith only [h0]) (show 0 < S from gaussianM_pos hs.law v _) hb (by linarith only [htop]) hu h1 h2 h3 hle
  have hm : gaussianM p v (-v k)- -v k ≤ S- -v j :=
    (gaussianM_difference hs.law v).antitone (neg_le_neg he)
  linarith only [hm,hf]

theorem poly18_max_bound [NeZero n] (ha : 1 < a) (htop : a ≤ 1.23) (hh : h ∈ Ioo 0 (log n))
    (hp : Law p) (he : entropy a p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy a q = h} p) (hn : ¬rankUpper p) :
    n ≤ rankN (poly18Radius (a-1)) := by
  obtain ⟨v,hs,hf⟩ := max_solution ha hh.1 hh.2 hp he hm
  have hl : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy a q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMaxOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  obtain ⟨k,_,ht⟩ := exists_min_image univ p univ_nonempty
  have ht' (l) := ht l (mem_univ _)
  obtain ⟨i,j,hkj,hji,hne,_⟩ := rank_upper_pair (fun l _ => ht' l) hf hn
  have hu := hs.poly18_gap ha htop (hf k) hkj.le hji (hkj.trans_le hji) hne
    (hs.rank_max_split ha (hf k) hkj hji hne hl)
  have hc := rankN_size hs.law (Subset.refl (positiveSupport p))
    (fun l _ => hs.rank_le ha (hf k) (ht' l)) hu.le
  rwa [support_all_iff.mp hf] at hc

end Selection
