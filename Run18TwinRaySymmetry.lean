import Run18ScaleSmoothResult

/-! Reflecting a signed binary offset exchanges the two blocks in every Gaussian moment. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y z a b : ℝ}

theorem twinray18_swap (k m r : ℕ) (d : ℝ) :
    upper17Moment k 0 m r (1/2) d 0 = upper17Moment m 0 k r (1/2) (-d) d := by
  rw [upper17Moment,upper17Moment]
  conv_rhs => rw [← integral_add_right_eq_self _ d]
  apply integral_congr_ae
  filter_upwards with t
  simp only [orbit11D,pow_zero,mul_one,add_neg_cancel_right,add_sub_cancel_right,sub_zero]
  ring

theorem twinray18_mass (k m : ℕ) (d : ℝ) :
    orbit11A k 0 m (1/2) d = orbit11C m 0 k (1/2) (-d) := by
  simpa only [upper17Moment,pow_zero,mul_one,orbit11A,orbit11C,orbit11J,neg_neg]
    using twinray18_swap k m 0 d

theorem twinray18_power (k m : ℕ) (α d : ℝ) :
    orbit11Power k 0 m α (1/2) d = orbit11Power m 0 k α (1/2) (-d) := by
  have he := twinray18_mass m k (-d)
  rw [neg_neg] at he
  simp only [orbit11Power,Nat.cast_zero,zero_mul,add_zero,twinray18_mass k m d,he]
  ring

end Selection
