import Run18DilationWindow
import TriadMoments

/-! Domination by the excess integral for any positive multiplicity. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m l : ℕ} {x y d a b : ℝ}

theorem dilation18_dom (hm : 0 < m) (hl : m ≤ l) {k : ℕ} (hk : 0 < k)
    (x y t : ℝ) : 0 ≤ dilation18Term m l x y t ∧
      dilation18Term m l x y t ≤ dilation18Area k y t := by
  have hw := dilation18_weight hm hl x t
  have hp := mul_pos (gaussianPhi_pos t) (gaussianPhi_pos (-(t+y)))
  refine ⟨(mul_pos hp hw.1).le,(mul_le_of_le_one_right hp.le hw.2).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (gaussianPhi_pos t).le
  have he : (gaussianPhi (t+y))^k ≤ gaussianPhi (t+y) := by
    rw [← Nat.succ_pred_eq_of_pos hk,pow_succ]
    exact mul_le_of_le_one_left (gaussianPhi_pos _).le
      (pow_le_one₀ (gaussianPhi_pos _).le (gaussianPhi_le_one _))
  linarith only [he,triad_phi_add_neg (t+y)]

theorem dilation18_term (hm : 0 < m) (hl : m ≤ l) {k : ℕ} (hk : 0 < k)
    (x : ℝ) (hi : Integrable (dilation18Area k y)) : Integrable (dilation18Term m l x y) := by
  have hme : Measurable (dilation18Term m l x y) :=
    (gaussianPhi_mono.measurable.mul (gaussianPhi_mono.measurable.comp
      (measurable_id.add_const y).neg)).mul (dilation18_mono hm hl x).measurable
  apply hi.mono' hme.aestronglyMeasurable
  filter_upwards with t
  obtain ⟨h0,h1⟩ := dilation18_dom hm hl hk x y t
  rwa [Real.norm_eq_abs,abs_of_nonneg h0]

end Selection
