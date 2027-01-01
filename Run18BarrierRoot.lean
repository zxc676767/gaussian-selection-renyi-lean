import Run18BarrierMass

/-! A sharper inequality at the binary entropy level. The small
coordinates are estimated relative to the leading mass. -/
noncomputable section
open Real Set
namespace Selection

variable {m : ℕ} {a b : ℝ}

theorem barrier18_split (hm : 0 < m) (hr : TwoRoot 1 m a (log 2) b) :
    exp (-((a-1)*log 2)) =
      b*b^(a-1) + (1-b)*((1-b)/(m:ℝ))^(a-1) := by
  have hb : 0 < b := lt_trans (by positivity) hr.1.1
  have ht := hr.small hm
  rw [show -((a-1)*log 2) = (1-a)*log 2 by ring,←hr.2,twoPower,Nat.cast_one,
    div_one,one_mul,barrier18_power a hb,barrier18_power a ht,←mul_assoc (m:ℝ),
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne']

theorem barrier18_dominant (hm : 0 < m) (ha : 1 < a)
    (hr : TwoRoot 1 m a (log 2) b) : 1/2 < b := by
  have hl := hr.order (by decide) hm
  rw [Nat.cast_one,div_one] at hl
  have hg := Real.rpow_lt_rpow (hr.small hm).le hl (sub_pos.mpr ha)
  have he : ((1:ℝ)/2)^(a-1) = exp (-((a-1)*log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : 0 < (1:ℝ)/2),one_div,log_inv,neg_mul,mul_comm]
  by_contra! h
  have hb : 0 ≤ b := (hr.small hm).le.trans hl.le
  have hs := (Real.rpow_le_rpow hb h (sub_nonneg.mpr ha.le)).trans_eq he
  have hu := mul_lt_mul_of_pos_left hg (sub_pos.mpr hr.1.2)
  linarith only [barrier18_split hm hr,hu,hs]

def barrier18R (a : ℝ) := exp (-((a-1)*log 2)/a)

theorem barrier18_root (ha : 1 < a) :
    (barrier18R a)^a = exp (-((a-1)*log 2)) := by
  rw [barrier18R,←Real.exp_mul,div_mul_cancel₀ _ (zero_lt_one.trans ha).ne']

theorem barrier18_root_ge (hm : 0 < m) (ha : 1 < a)
    (hr : TwoRoot 1 m a (log 2) b) : b ≤ barrier18R a := by
  have hg : 0 < barrier18R a := exp_pos _
  have hb : 0 < b := lt_trans (by positivity) hr.1.1
  apply (Real.rpow_le_rpow_iff hb.le hg.le (zero_lt_one.trans ha)).mp
  rw [barrier18_root ha,barrier18_split hm hr,barrier18_power a hb]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr.1.2.le)
    (Real.rpow_nonneg (hr.small hm).le _))

end Selection
