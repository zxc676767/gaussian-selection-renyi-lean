import Run18RegimeSign
import Run18ExchangeRateRate

/-! The sufficient test and its consequence for the upper endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q v : Fin n → ℝ} {i j k w : Fin n}
  {a h b E x z r u s t c d : ℝ}

def Spread18Test (n : ℕ) (a h : ℝ) : Prop :=
  a*(1+2*regime18E n (bandtest18K h))*min12J ((a-1)*bandtest18U n a h) <
    2*(1-regime18E n (bandtest18K h))

theorem spread18_upper (ha : 1 < a) (he : 0 ≤ E)
    (hb : 0 < b) (hz : 0 < z) (hu : z ≤ u)
    (ht : a*(1+2*E)*min12J ((a-1)*u) < 2*(1-E))
    (hr : z ≤ (1+2*E)*b) :
    exchangerate18C a z < 2*(1-E)*b := by
  have hp := sub_pos.mpr ha
  have hg := bandtest18_growth.monotoneOn (mul_pos hp hz)
    (mul_pos hp (hz.trans_le hu)) (mul_le_mul_of_nonneg_left hu hp.le)
  have hc := bandtest18_positive (mul_pos hp hz)
  have ha' := zero_lt_one.trans ha
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right ht hb)
  rw [exchangerate18C]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hr ha'.le) hg hc.le
    (show 0 ≤ a*((1+2*E)*b) by positivity)
  exact hh.trans_eq (by ring)

theorem spread18_small (ha : 1 < a) (he : 0 ≤ regime18E n (bandtest18K h))
    (hu : 0 < bandtest18U n a h) (ht : Spread18Test n a h) : Regime18Small n a h := by
  have hc := bandtest18_positive (mul_pos (sub_pos.mpr ha) hu)
  have hf := one_le_mul_of_one_le_of_one_le ha.le (show 1 ≤ 1+2*regime18E n (bandtest18K h)
    by linarith only [he])
  exact (le_mul_of_one_le_left hc.le hf).trans_lt ht

end Selection
