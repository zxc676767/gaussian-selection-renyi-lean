import Run18ApexCeiling
import Run18ApexFour
import Run18CrestResult

/-! Simultaneous support estimates in the two unbounded ranges. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {b h : ℝ} {p : Fin n → ℝ}

def apex18Goal (n : ℕ) (b h : ℝ) :=
  min (floor18U n b) (max (floor18T b h) (crest18U (max (rare18T b h) 0)))

theorem apex18_basic (hb : 0 < b) (hp : Orbit11Opt false (1+b) h p) :
    floor18T b h ≤ floor18U (positiveSupport p).card b ∧
    floor18U (positiveSupport p).card b ≤ floor18U n b := by
  have ha : 1 < 1+b := by linarith only [hb]
  have hl : (positiveSupport p).card ≤ n := by simpa using (positiveSupport p).card_le_univ
  exact ⟨mul_le_mul_of_nonneg_left (hp.2.1.symm.trans_le (entropy_le_log_support hp.1 ha))
      (by positivity : 0 ≤ 2*b),
    mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr (support_pos hp.1)) (Nat.cast_le.mpr hl))
      (by positivity : 0 ≤ 2*b)⟩

theorem apex18_standard (hb : 0 < b) (hh : 0 < h) (hp : Orbit11Opt false (1+b) h p)
    (he : smallEnd p) :
    floor18U (positiveSupport p).card b ≤ floor18T b h + 2*b*log 2 := by
  have hk := smallEnd_support (show 1 < 1+b by linarith only [hb]) hp.1 hp.2.1 he
  have ht : ((positiveSupport p).card:ℝ) ≤ exp h * 2 := by
    rw [hk]
    exact (Nat.ceil_lt_add_one (exp_pos h).le).le.trans (by
      linarith only [Real.one_lt_exp_iff.mpr hh])
  have hl := log_le_log (Nat.cast_pos.mpr (support_pos hp.1)) ht
  rw [log_mul (exp_pos _).ne' (by norm_num),log_exp] at hl
  unfold floor18U floor18T
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

theorem apex18_high (hb : b ∈ Ioc (0:ℝ) (1/5)) (hp : Orbit11Opt false (1+b) h p)
    (ht : 4 ≤ floor18T b h) : smallEnd p := by
  by_contra he
  have hv := (apex18_basic hb.1 hp).1
  have hs : (positiveSupport p).card ≤ dagger18Size b :=
    (dagger18_max hb.1).2 (Or.inr ⟨n,inferInstance,p,h,hp,he,rfl⟩)
  have hu := log_le_log (Nat.cast_pos.mpr (support_pos hp.1)) (Nat.cast_le.mpr hs)
  exact (apex18_ceiling hb).not_le ((ht.trans hv).trans
    (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) hb.1.le)))

end Selection
