import Run18DilationWindow
import TriadMoments

/-! Gaussian domination of the excess integrand over the entire line. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m l : ℕ} {x y d a b : ℝ}

theorem dilation18_bernoulli (ha : a ∈ Icc 0 1) (m : ℕ) :
    1-a^m ≤ m*(1-a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hu := mul_le_of_le_one_left (sub_nonneg.mpr ha.2) (show a^m ≤ 1 from pow_le_one₀ ha.1 ha.2)
    rw [pow_succ,Nat.cast_succ]
    linarith only [hu,ih]

theorem dilation18_gaussian (hx : x ≤ 0) : gaussianPhi x ≤ exp (-(1/4)*x^2) := by
  have ht := gaussianPhi_shift (x/2) (-(x/2)) (by linarith)
  rw [show x/2- -(x/2) = x by ring,show -(x/2)*(x/2) = -(1/4)*x^2 by ring] at ht
  exact ht.trans (mul_le_of_le_one_right (exp_pos _).le (gaussianPhi_le_one _))

theorem dilation18_envelope (hx : 0 ≤ x) (m : ℕ) (t : ℝ) :
    |dilation18Area m x t| ≤ ((m:ℝ)+1)*exp (-(1/4)*t^2) := by
  have h0 := gaussianPhi_pos t
  have ha : gaussianPhi (t+x) ∈ Icc 0 1 := ⟨(gaussianPhi_pos _).le,gaussianPhi_le_one _⟩
  have hb : 0 ≤ 1-(gaussianPhi (t+x))^m := sub_nonneg.mpr (pow_le_one₀ ha.1 ha.2)
  rw [dilation18Area,abs_of_nonneg (mul_nonneg h0.le hb)]
  rcases le_total t 0 with ht|ht
  · have hu : 1-(gaussianPhi (t+x))^m ≤ 1 := sub_le_self _ (pow_nonneg ha.1 m)
    exact ((mul_le_of_le_one_right h0.le hu).trans (dilation18_gaussian ht)).trans
      (le_mul_of_one_le_left (exp_pos _).le (le_add_of_nonneg_left (Nat.cast_nonneg m)))
  have hc := dilation18_gaussian (neg_nonpos.mpr ht)
  rw [neg_sq] at hc
  have he : 1-gaussianPhi (t+x) ≤ exp (-(1/4)*t^2) := by
    linarith only [triad_phi_add_neg t,gaussianPhi_mono (le_add_of_nonneg_right hx : t ≤ t+x),hc]
  apply (mul_le_of_le_one_left hb (gaussianPhi_le_one t)).trans
  exact (dilation18_bernoulli ha m).trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) he (sub_nonneg.mpr ha.2) (by positivity))

theorem dilation18_area (m : ℕ) (hx : 0 ≤ x) : Integrable (dilation18Area m x) := by
  have hme : Measurable (dilation18Area m x) :=
    gaussianPhi_mono.measurable.mul (measurable_const.sub
      ((gaussianPhi_mono.measurable.comp (measurable_id.add_const x)).pow_const m))
  exact ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).const_mul
    ((m:ℝ)+1)).mono' hme.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]
      exact dilation18_envelope hx m t)

end Selection
