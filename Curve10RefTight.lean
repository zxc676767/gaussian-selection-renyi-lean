import Curve10RefRise
import Curve10RefPrefix

noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h : ℝ} {i j k : Fin n}

theorem PriceSolution.curve10_ref_rank_cut (hs : PriceSolution α h p v) (ha : 1 < α)
    (hb0 : 1/37 ≤ α-1)
    (hk : 0 < p k) (hkj : p k ≤ p j) (hji : p j ≤ p i) (hki : p k < p i)
    (hx : divided (scorePower p v α) (v i) (v j) ≤ divided (scorePower p v α) (v j) (v k)) :
    gaussianM p v (-v j) < 10 := by
  let J := gaussianJ p v
  let U := secRate J (v i) (v j)
  let V := secRate J (v j) (v k)
  let S := gaussianM p v (-v j)
  have hj := hk.trans_le hkj
  have hd := hs.rank_le ha hj hji
  have he := hs.rank_le ha hk hkj
  have h0 := hs.ordered ha hk hki
  have hb := sub_pos.mpr ha
  have hJ := gaussianJ_differentiable hs.law v
  have hpos := gaussianJ_pos hs.law v
  unfold scorePower at hx
  rw [rise_divided hJ hpos hd, fall_divided hJ hpos he] at hx
  have hle : rise (v i-v j) ((α-1)*U) ≤ fall (v j-v k) ((α-1)*V) :=
    le_of_mul_le_mul_left hx (rpow_pos_of_pos (hpos _) _)
  have hh : S < 10 := by
    by_contra! hm
    have hlu : S ≤ U+(v i-v j)/2 := by
      simpa only [S,gaussianM,neg_neg] using (secRate_bounds hs.law v hd).1
    have hlv : V ≤ S+(v j-v k)/2 := by
      simpa only [S,gaussianM,neg_neg] using (secRate_bounds hs.law v he).2
    have hl : (α-1)*S ≤ rise (v i-v j) ((α-1)*U) := by
      rcases hd.eq_or_lt with hd'|hd'
      · have h1 : S ≤ U := by linarith
        exact (mul_le_mul_of_nonneg_left h1 hb.le).trans (rank_rise_basic (sub_nonneg.mpr hd) _)
      exact (curve10_ref_rise (sub_pos.mpr hd') hm hb0 hlu (hs.curve10_ref_area (hk.trans hki) hd' hm)).le
    rcases he.eq_or_lt with he'|he'
    · have hd' := he'.symm.trans_lt h0
      have hh' := curve10_ref_rise (sub_pos.mpr hd') hm hb0 hlu (hs.curve10_ref_area (hk.trans hki) hd' hm)
      rw [show v j-v k = 0 by linarith,fall,if_pos rfl] at hle
      exact hh'.not_le (hle.trans (mul_le_mul_of_nonneg_left (by linarith) hb.le))
    exact (curve10_ref_fall (sub_pos.mpr he') hm hb0 hlv).not_le (hl.trans hle)
  exact hh

variable [NeZero n]

theorem PriceSolution.curve10_ref_min_exception (hs : PriceSolution α h p v) (ha : 1 < α)
    (hb0 : 1/37 ≤ α-1)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (hn : ¬smallEnd p) :
    (positiveSupport p).card ≤ 1 + rankN 10 := by
  obtain ⟨k,hk,ht⟩ := exists_min_image (positiveSupport p) p (card_pos.mp (support_pos hs.law))
  have hk' := mem_positiveSupport.mp hk
  obtain ⟨i,j,hj,hkj,hji,hne,hl⟩ :=
    rank_lower_pair hs.law (fun l h => ht l (mem_positiveSupport.mpr h)) hn
  have hr := hs.curve10_ref_rank_cut ha hb0 hk' hkj hji.le (hkj.trans_lt hji)
    (hs.rank_min_split ha hk' hkj hji hne hm)
  have hc := rankN_size hs.law (erase_subset k (positiveSupport p))
    (fun l h => hs.rank_le ha hj (hl l h)) hr.le
  rw [card_erase_of_mem hk] at hc
  omega

theorem PriceSolution.curve10_ref_max_exception (hs : PriceSolution α h p v) (ha : 1 < α)
    (hb0 : 1/37 ≤ α-1)
    (hp : ∀ l, 0 < p l)
    (hm : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (hn : ¬rankUpper p) :
    ∃ k, (∀ l, p k ≤ p l) ∧ (rankAbove p k).card ≤ rankN 10 := by
  obtain ⟨k,_,ht⟩ := exists_min_image univ p univ_nonempty
  have ht' (l) := ht l (mem_univ _)
  obtain ⟨i,j,hkj,hji,hne,hl⟩ := rank_upper_pair (fun l _ => ht' l) hp hn
  have hr := hs.curve10_ref_rank_cut ha hb0 (hp k) hkj.le hji (hkj.trans_le hji)
    (hs.rank_max_split ha (hp k) hkj hji hne hm)
  exact ⟨k,ht',rankN_size hs.law (filter_subset _ _)
    (fun l h => hs.rank_le ha (hp j) (hl l h)) hr.le⟩

end Selection
