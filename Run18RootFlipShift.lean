import Run18RootArcAnalytic

/-! Swapping the first two groups across the zero boundary requires a common translation of the offsets. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootflip18_first (k l m : ℕ) (d w : ℝ) (hu : u < 0) :
    orbit11J l k m (-u/(1-u)) ((1-u)*d) w =
      orbit11J k l m u d (w-u*d) := by
  have hn : 1-u ≠ 0 := by linarith
  have he : -u/(1-u)*((1-u)*d) = -(u*d) := by field_simp; ring
  unfold orbit11J
  conv_rhs => rw [← MeasureTheory.integral_sub_right_eq_self _ (u*d)]
  congr 1
  funext t
  rw [orbit11D,orbit11D,he,sub_add_cancel,
    show t-u*d-(w-u*d) = t-w by ring,show t+((1-u)*d) = t-u*d+d by ring]
  rw [sub_eq_add_neg t (u*d)]
  ring

theorem rootflip18_last (k l m : ℕ) (d w : ℝ) (hu : 1 < u) :
    orbit11J k m l (1/u) (u*d) w = orbit11J k l m u d w := by
  have hn := (zero_lt_one.trans hu).ne'
  have he : 1/u*(u*d) = d := by field_simp
  unfold orbit11J
  congr 1
  funext t
  rw [orbit11D,orbit11D,he]
  ring

end Selection
