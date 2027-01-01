import Run18ApexDepth

/-! A numerical cutoff independent of the ambient dimension, valid
at every order in the displayed range. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem apex18_four : 2*log (1+2*dagger18Z) < 4 := by
  have ht : (7:ℝ) < exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    have h : 27/10 < exp 1 := by linarith only [exp_one_gt_d9]
    have hh := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 27/10) h
    linarith only [hh]
  have hz := floor18_z_pos.trans dagger18_point.bounds.1
  have he : log (1+2*dagger18Z) < 2 :=
    (log_lt_iff_lt_exp (by positivity)).mpr (by linarith only [ht,dagger18_point.bounds.2.1])
  linarith only [he]

theorem apex18_low {b h : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) (hd : 4 ≤ rare18T b h) :
    h < log 2 := by
  by_contra! hh
  have hl : 1/2 ≤ h := by linarith only [hh,log_two_gt_d9]
  have ht := log_le_log (by norm_num : (0:ℝ)<1/2) hl
  rw [one_div,log_inv] at ht
  have hx : -1 ≤ log h := by linarith only [ht,log_two_lt_d9]
  unfold rare18T at hd
  linarith only [hd,hb.2,mul_le_mul_of_nonneg_left hx hb.1.le]

theorem apex18_deep {n : ℕ} [NeZero n] {b h : ℝ} {p : Fin n → ℝ}
    (hb : b ∈ Ioc (0:ℝ) 1) (hh : 0 < h) (hd : 4 ≤ max (rare18T b h) 0)
    (hp : Orbit11Opt false (1+b) h p) : (positiveSupport p).card = 2 := by
  have ht := (le_max_iff.mp hd).resolve_right (by norm_num)
  exact apex18_binary ⟨hb,hh,apex18_low hb ht⟩ hp (apex18_four.trans_le ht)

end Selection
