import TiltWeighted

/-! Exact interpolation along a supporting line. The left endpoint may
have zero margin. The right endpoint must be strictly positive. -/
noncomputable section
namespace Selection

def zoneWeight (y : ℝ) := 1-0.091*y^2/2

def zoneMargin (y m Q : ℝ) :=
  zoneWeight y * (Q-0.77*m^2) + 0.091*y*m

def zoneLine (y d r u q m : ℝ) :=
  zoneWeight y * (r*(m-u) + d*(q-0.77*m^2)) + 0.091*y*m*d

def zoneTail (y m : ℝ) := zoneWeight y * (0.23*m^2-1) + 0.091*y*m

theorem zoneWeight_pos {y : ℝ} (hy : y ∈ Set.Ioo (-3:ℝ) 3) :
    0 < zoneWeight y :=
  SharpGap.tilt_weight_pos (by norm_num) (by norm_num) (Set.Ioo_subset_Icc_self hy)

theorem zone_interpolate {y d r u q a b m : ℝ}
    (hw : 0 < zoneWeight y) (hd : 0 < d)
    (ha : 0 ≤ zoneLine y d r u q a) (hb : 0 < zoneLine y d r u q b)
    (ham : a < m) (hmb : m ≤ b) : 0 < zoneLine y d r u q m := by
  have he : (b-a)*zoneLine y d r u q m =
      (b-m)*zoneLine y d r u q a + (m-a)*zoneLine y d r u q b +
        0.77*zoneWeight y*d*(m-a)*(b-m)*(b-a) := by
    unfold zoneLine
    ring
  have h1 := sub_pos.mpr ham
  have h2 := sub_nonneg.mpr hmb
  have h3 := sub_pos.mpr (ham.trans_le hmb)
  apply pos_of_mul_pos_right _ h3.le
  rw [he]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (mul_nonneg h2 ha) (mul_pos h1 hb)) (by positivity)

theorem zone_after {y a m : ℝ} (hw : 0 < zoneWeight y)
    (ha : 0 < a) (ham : a ≤ m) (ht : 0 < zoneTail y a) : 0 < zoneTail y m := by
  have he : a * zoneTail y m =
      m * zoneTail y a + zoneWeight y * (m-a) * (0.23*a*m+1) := by
    unfold zoneTail
    ring
  have hm := ha.trans_le ham
  have hh := sub_nonneg.mpr ham
  apply pos_of_mul_pos_right _ ha.le
  rw [he]
  exact add_pos_of_pos_of_nonneg (mul_pos hm ht) (by positivity)

theorem zone_from_line {y d r u q m Q : ℝ}
    (hw : 0 < zoneWeight y) (hd : 0 < d)
    (hs : r*(m-u) ≤ d*(Q-q)) (hm : 0 < zoneLine y d r u q m) :
    0 < zoneMargin y m Q := by
  apply pos_of_mul_pos_right _ hd.le
  unfold zoneMargin
  unfold zoneLine at hm
  linarith only [hm,mul_le_mul_of_nonneg_left hs hw.le]

theorem zone_from_tail {y m Q : ℝ} (hw : 0 < zoneWeight y)
    (hs : m^2-1 < Q) (hm : 0 < zoneTail y m) : 0 < zoneMargin y m Q := by
  unfold zoneMargin
  unfold zoneTail at hm
  linarith only [hm,mul_lt_mul_of_pos_left hs hw]

end Selection
