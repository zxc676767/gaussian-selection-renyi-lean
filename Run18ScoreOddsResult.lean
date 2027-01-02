import Run18ScoreOddsDensity

/-! An explicit two-sided bound for the runner-up winning probability, uniform over all remaining masses including zeros. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem PriceSolution.scoreodds18_result (hs : PriceSolution a h p v) (ha : 1 < a)
    (hi : 0 < p i) (hj : 0 < p j) (hne : i ≠ j)
    (ho : ∀ k, k ≠ i → p k ≤ p j) (he : v i - v j = x) :
    scoreodds18B x * (1 - (n:ℝ)*exp (4-x)) ≤ p j ∧ p j ≤ scoreodds18B x := by
  obtain ⟨hf,h1⟩ := near_mass hs.law v (-v j)
  have hb : (∫ t, cross (-x) t) = scoreodds18B x := pairWin_eq _
  have hg := hf.mul_const (p j)
  have hm : (∫ t, nearDensity p v (-v j) t * p j) = p j := by
    rw [integral_mul_right,h1,one_mul]
  constructor
  · have hl := integral_mono ((cross_integrable (-x)).sub hg)
      ((lowband18_tilt_mass x (-2) 1).1.const_mul (n:ℝ))
      (hs.scoreodds18_density ha hi hj hne ho he)
    simp only [Pi.sub_apply] at hl
    rw [integral_sub (cross_integrable (-x)) hg,integral_mul_left,hb,hm] at hl
    linarith only [hl,mul_le_mul_of_nonneg_left (scoreodds18_mass x) (Nat.cast_nonneg n)]
  have hu := integral_mono hg (cross_integrable (v j-v i))
    (hs.lowband18_density hi hj hne)
  rw [← neg_sub (v i) (v j),he,hb,hm] at hu
  exact hu

end Selection
