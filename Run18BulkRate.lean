import Run18BulkFloor
import Run18PolyFifth

/-! Except for the smallest mass, a leading secant has bounded
slope once the tail separation in units of a - 1 has a positive lower bound. -/
noncomputable section
open Real SharpGap Set Filter
open scoped Topology
namespace Selection


def bulk18Space (n : ℕ) (b : ℝ) := b*(barrier18K n-1-rankR b)

variable {n : ℕ} [NeZero n] {p v : Fin n → ℝ} {a h D : ℝ} {i j k : Fin n}

theorem PriceSolution.bulk18_rate (hs : PriceSolution a h p v) (ha : 1 < a)
    (hp : ∀ l, 0 < p l) (hk : ∀ l, p k ≤ p l)
    (hkj : p k < p j) (hji : p j ≤ p i)
    (hx : divided (scorePower p v a) (v i) (v j) ≤ divided (scorePower p v a) (v j) (v k))
    (hd : 0 < D) (hD : D ≤ bulk18Space n (a-1)) :
    secRate (gaussianJ p v) (v i) (v j) < 1/D := by
  have he := hs.ordered ha (hp k) hkj
  have hu := hs.rank_le ha (hp j) hji
  have hh := (hs.rank_cut ha (hp k) hkj.le hji (hkj.trans_le hji) hx).1
  have hb := sub_pos.mpr ha
  have ht := (gaussianM_difference hs.law v).antitone (neg_le_neg he.le)
  have hw : D ≤ (a-1)*(v j-v k) := by
    apply hD.trans
    unfold bulk18Space
    apply mul_le_mul_of_nonneg_left _ hb.le
    linarith only [hs.bulk18_floor ha hp hk,ht,hh]
  let J := gaussianJ p v
  let U := secRate J (v i) (v j)
  let V := secRate J (v j) (v k)
  have hdv := gaussianJ_differentiable hs.law v
  have hpos := gaussianJ_pos hs.law v
  unfold scorePower at hx
  rw [rise_divided hdv hpos hu,fall_divided hdv hpos he.le] at hx
  have hle : rise (v i-v j) ((a-1)*U) ≤ fall (v j-v k) ((a-1)*V) :=
    le_of_mul_le_mul_left hx (rpow_pos_of_pos (hpos _) _)
  have hc := mul_le_mul_of_nonneg_left
    ((rank_rise_basic (sub_nonneg.mpr hu) _).trans hle) (sub_nonneg.mpr he.le)
  have hf := hc.trans_lt (poly18_fall (sub_nonneg.mpr he.le))
  have hr : 0 ≤ U := (div_nonneg (sub_nonneg.mpr hu) (by norm_num : (0:ℝ) ≤ 4)).trans
    (hs.rank_rate (hp i) hu).1
  change U < 1/D
  rw [lt_div_iff₀ hd]
  linarith only [hf,mul_le_mul_of_nonneg_left hw hr]

end Selection
