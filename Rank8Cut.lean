import Rank8Rate

noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h a T η : ℝ} {i j k : Fin n}

def rankR (β : ℝ) := 3 / √β
def rankU (β : ℝ) := rankR β + 1/(β*rankMean 1)

theorem rank_rise_basic {x : ℝ} (hx : 0 ≤ x) (z : ℝ) : z ≤ rise x z := by
  rw [rise]
  split_ifs with h
  · exact le_rfl
  rw [le_div_iff₀ (lt_of_le_of_ne hx (Ne.symm h))]
  linarith only [add_one_le_exp (x*z)]

theorem PriceSolution.rank_cut (hs : PriceSolution α h p v) (ha : 1 < α)
    (hk : 0 < p k) (hkj : p k ≤ p j) (hji : p j ≤ p i) (hki : p k < p i)
    (hx : divided (scorePower p v α) (v i) (v j) ≤ divided (scorePower p v α) (v j) (v k)) :
    gaussianM p v (-v j) < rankR (α-1) ∧ gaussianM p v (-v k) < rankU (α-1) := by
  let J := gaussianJ p v
  let U := secRate J (v i) (v j)
  let V := secRate J (v j) (v k)
  let S := gaussianM p v (-v j)
  have hj := hk.trans_le hkj
  have hd := hs.rank_le ha hj hji
  have he := hs.rank_le ha hk hkj
  have h0 := hs.ordered ha hk hki
  have hb := sub_pos.mpr ha
  have hp : 0 < S := gaussianM_pos hs.law v _
  obtain ⟨hq,hu⟩ := hs.rank_rate (hk.trans hki) hd
  have hJ := gaussianJ_differentiable hs.law v
  have hpos := gaussianJ_pos hs.law v
  unfold scorePower at hx
  rw [rise_divided hJ hpos hd, fall_divided hJ hpos he] at hx
  have hle : rise (v i-v j) ((α-1)*U) ≤ fall (v j-v k) ((α-1)*V) :=
    le_of_mul_le_mul_left hx (rpow_pos_of_pos (hpos _) _)
  have hh : S < rankR (α-1) := by
    by_contra! hm
    have hc : 9 ≤ (α-1)*S^2 := by
      unfold rankR at hm
      rw [div_le_iff₀ (sqrt_pos.mpr hb)] at hm
      have hc := pow_le_pow_left₀ (by norm_num) hm 2
      rw [mul_pow,Real.sq_sqrt hb.le] at hc
      linarith
    have hlu : S ≤ U+(v i-v j)/2 := by
      simpa only [S,gaussianM,neg_neg] using (secRate_bounds hs.law v hd).1
    have hlv : V ≤ S+(v j-v k)/2 := by
      simpa only [S,gaussianM,neg_neg] using (secRate_bounds hs.law v he).2
    have hl : (α-1)*S ≤ rise (v i-v j) ((α-1)*U) := by
      rcases hd.eq_or_lt with hd'|hd'
      · have h1 : S ≤ U := by linarith
        exact (mul_le_mul_of_nonneg_left h1 hb.le).trans (rank_rise_basic (sub_nonneg.mpr hd) _)
      exact (rank_rise (sub_pos.mpr hd') hp hb hc hlu hq).le
    rcases he.eq_or_lt with he'|he'
    · have hh' := rank_rise (sub_pos.mpr (he'.symm.trans_lt h0)) hp hb hc hlu hq
      rw [show v j-v k = 0 by linarith,fall,if_pos rfl] at hle
      exact hh'.not_le (hle.trans (mul_le_mul_of_nonneg_left (by linarith) hb.le))
    exact (rank_fall (sub_pos.mpr he') hp hb hc hlv).not_le (hl.trans hle)
  refine ⟨hh,?_⟩
  have ht : gaussianM p v (-v k)- -v k ≤ S- -v j :=
    (gaussianM_difference hs.law v).antitone (neg_le_neg he)
  have hz := mul_pos hb (rankMean_pos (show 0 < 1 by decide))
  have hr : v j-v k < 1/((α-1)*rankMean 1) := by
    rcases he.eq_or_lt with he'|he'
    · rw [he',sub_self]
      exact one_div_pos.mpr hz
    have hg := ((mul_le_mul_of_nonneg_left hu hb.le).trans
      (rank_rise_basic (sub_nonneg.mpr hd) _)).trans hle
    rw [fall,if_neg (sub_pos.mpr he').ne',le_div_iff₀ (sub_pos.mpr he')] at hg
    rw [lt_div_iff₀ hz]
    linarith only [hg,exp_pos (-((v j-v k)*((α-1)*V)))]
  unfold rankU
  linarith only [ht,hh,hr]

end Selection
