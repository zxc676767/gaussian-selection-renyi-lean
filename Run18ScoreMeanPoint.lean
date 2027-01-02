import Run18ScoreOddsTilt

/-! Compare the first moment without dividing by the distance between any two follower masses. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem PriceSolution.scoremean18_point (hs : PriceSolution a h p v)
    (hi : 0 < p i) (hj : 0 < p j) (hne : i ≠ j) (he : v i - v j = x)
    (hu : 0 < u) (t : ℝ) :
    u*(nearDensity p v (-v j) t * millsL t * p j) ≤
      lowband18Tilt x u 0 t - cross (-x) t + u*lowband18Tilt x (-2) 1 t := by
  have hc : 0 ≤ cross (-x) t :=
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPhi_pos _).le
  have hd := hs.lowband18_density hi hj hne t
  rw [← neg_sub (v i) (v j),he] at hd
  have hl := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hd (millsL_pos t).le) hu.le
  have hm : u*millsL t ≤ exp (u*t)-1+u*exp (2-2*t) := by
    rw [millsL]
    linarith only [add_one_le_exp (u*t),mul_le_mul_of_nonneg_left (scoreodds18_mills t) hu.le]
  rw [← lowband18_tilt,sub_zero,← scoreodds18_tilt]
  linarith only [hl,mul_le_mul_of_nonneg_left hm hc]

end Selection
