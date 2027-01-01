import Run18TurnSides
import Run18TurnUnder

/-! Apply the Gaussian identity to one block at a time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m r n : ℕ} [NeZero n] (A : Fin n → Fin m → ℝ) (B : Fin n → Fin r → ℝ)
  (d : Fin n → ℝ) (t : ℝ)

theorem turn18_first :
    (∫ z, gibbs18Mean (turn18Y A B d t z) (turn18Left r A z)
      ∂(gaussianSpace m).prod (gaussianSpace r)) =
      cos t * ∫ z, gibbs18Energy (turn18Y A B d t z) A
        ∂(gaussianSpace m).prod (gaussianSpace r) := by
  have ha := turn18_left r A
  have hx := turn18_path_int ha (turn18_right m B) d t
  have hi := turn18_mean_int hx ha
  have he := turn18_E (μ := (gaussianSpace m).prod (gaussianSpace r)) A (turn18_Y A B d t)
  change (∫ z, gibbs18Mean (turn18Path (turn18Left r A) (turn18Right m B) d t z)
    (turn18Left r A z) ∂(gaussianSpace m).prod (gaussianSpace r)) = _
  rw [integral_prod_symm _ hi,integral_prod_symm _ he,← integral_mul_left]
  apply integral_congr_ae
  filter_upwards with y
  exact gibbs18_master ((turn18_Y A B d t).comp (continuous_id.prod_mk continuous_const))
    (turn18_fst A B d t y)

theorem turn18_second :
    (∫ z, gibbs18Mean (turn18Y A B d t z) (turn18Right m B z)
      ∂(gaussianSpace m).prod (gaussianSpace r)) =
      sin t * ∫ z, gibbs18Energy (turn18Y A B d t z) B
        ∂(gaussianSpace m).prod (gaussianSpace r) := by
  have hb := turn18_right m B
  have hx := turn18_path_int (turn18_left r A) hb d t
  have hi := turn18_mean_int hx hb
  have he := turn18_E (μ := (gaussianSpace m).prod (gaussianSpace r)) B (turn18_Y A B d t)
  change (∫ z, gibbs18Mean (turn18Path (turn18Left r A) (turn18Right m B) d t z)
    (turn18Right m B z) ∂(gaussianSpace m).prod (gaussianSpace r)) = _
  rw [integral_prod _ hi,integral_prod _ he,← integral_mul_left]
  apply integral_congr_ae
  filter_upwards with x
  exact gibbs18_master ((turn18_Y A B d t).comp (continuous_const.prod_mk continuous_id))
    (turn18_snd A B d t x)

end Selection
