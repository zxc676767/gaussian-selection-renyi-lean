import Run18FloorSpan
import Rank8Cut
import Rank8Split

/-! Split two equal minor atoms. Keeping the full exponential in the
one-sided secant estimate gives the sharp limiting obstruction. -/
noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} [NeZero n] {b h : ℝ} {p v : Fin n → ℝ} {i j k : Fin n}

theorem PriceSolution.floor18_necessary (hs : PriceSolution (1+b) h p v)
    (hb : 0 < b) (hk : 0 < p k) (hkj : p k = p j) (hji : p j < p i) (hne : j ≠ k)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy (1+b) q = h ∧ positiveSupport q = positiveSupport p} p) :
    let x := v i-v j
    let S := gaussianM p v (-v j)
    b*S*x-b*x^2/2 ≤ log (1+b*S*x) := by
  let J := gaussianJ p v
  let U := secRate J (v i) (v j)
  let V := secRate J (v j) (v k)
  let S := gaussianM p v (-v j)
  have ha : 1 < 1+b := by linarith only [hb]
  have hj := hk.trans_eq hkj
  have hd := hs.ordered ha hj hji
  have he := hs.rank_le ha hk hkj.le
  have he' := he.antisymm (hs.rank_le ha hj hkj.ge)
  have hp : 0 < S := gaussianM_pos hs.law v _
  have hJ := gaussianJ_differentiable hs.law v
  have hpos := gaussianJ_pos hs.law v
  have hx := hs.rank_min_split ha hk hkj.le hji hne hm
  unfold scorePower at hx
  rw [rise_divided hJ hpos hd.le,fall_divided hJ hpos he] at hx
  have hle : rise (v i-v j) ((1+b-1)*U) ≤ fall (v j-v k) ((1+b-1)*V) :=
    le_of_mul_le_mul_left hx (rpow_pos_of_pos (hpos _) _)
  have hlu : S ≤ U+(v i-v j)/2 := by
    simpa only [S,gaussianM,neg_neg] using (secRate_bounds hs.law v hd.le).1
  have hlv : V ≤ S+(v j-v k)/2 := by
    simpa only [S,gaussianM,neg_neg] using (secRate_bounds hs.law v he).2
  have hg := sub_pos.mpr hd
  rw [show 1+b-1 = b by ring,show v j-v k = 0 by linarith only [he'],
    fall,if_pos rfl,rise,if_neg hg.ne',div_le_iff₀ hg] at hle
  have hv : V ≤ S := by linarith only [hlv,he']
  have hlog : (v i-v j)*(b*U) ≤ log (1+b*S*(v i-v j)) := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith only [hle,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hb.le) hg.le]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hlu (mul_pos hb hg).le]) hlog

end Selection
