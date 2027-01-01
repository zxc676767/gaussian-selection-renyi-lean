import Run18BarrierRoot

noncomputable section
open Real Set
namespace Selection

theorem barrier18_refined {m : ℕ} {a b : ℝ} (hm : 0 < m) (ha : 1 < a)
    (hr : TwoRoot 1 m a (log 2) b) :
    (1-b)*(1-exp (-((a-1)*log m))) ≤ 1-barrier18R a := by
  have hp := barrier18_dominant hm ha hr
  have hb := barrier18_root_ge hm ha hr
  have hg : 0 < barrier18R a := exp_pos _
  have hx := Nat.cast_pos (α := ℝ) |>.mpr hm
  have h1 := Real.rpow_le_rpow (by linarith : 0 ≤ b) hb (sub_nonneg.mpr ha.le)
  have h2 := Real.rpow_le_rpow (sub_nonneg.mpr hr.1.2.le)
    (show 1-b ≤ barrier18R a by linarith only [hp,hb]) (sub_nonneg.mpr ha.le)
  have he : ((1-b)/(m:ℝ))^(a-1) ≤
      (barrier18R a)^(a-1)*exp (-((a-1)*log m)) := by
    rw [Real.div_rpow (sub_nonneg.mpr hr.1.2.le) hx.le,exp_neg,
      mul_comm (a-1) (log _),←Real.rpow_def_of_pos hx,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h2 (Real.rpow_nonneg hx.le _)
  have ht := (barrier18_root ha).trans (barrier18_split hm hr)
  rw [barrier18_power a hg] at ht
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hg (a-1))
  have hu := mul_le_mul_of_nonneg_left h1 (by linarith only [hp] : 0 ≤ b)
  have hv := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hr.1.2.le)
  linarith only [ht,hu,hv]

end Selection
