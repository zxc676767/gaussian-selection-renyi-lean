import ScoreDerivBound
import MillsBase

/-! Differentiate the common integral by translating the product.
The proof includes all real displacements, including off-support prices. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

def shiftedScore (p c : Fin n → ℝ) (y t : ℝ) : ℝ :=
  gaussianK p c (t+y) * gaussianOmega t

def scoreDerivative (p c : Fin n → ℝ) (y t : ℝ) : ℝ :=
  ∑ i ∈ positiveSupport p, (∏ j ∈ (positiveSupport p).erase i, gaussianPhi (t+y-c j)) *
    gaussianPDFReal 0 1 (t+y-c i) * gaussianOmega t

def scoreSumBound (p c : Fin n → ℝ) (y t : ℝ) : ℝ :=
  ∑ i ∈ positiveSupport p, scoreMajorant (y+1-c i) t

theorem gaussianJ_shifted (p c : Fin n → ℝ) (y : ℝ) :
    gaussianJ p c y = ∫ t, shiftedScore p c y t := by
  unfold gaussianJ
  conv_lhs => rw [← integral_add_right_eq_self _ y]
  simp only [add_sub_cancel_right, shiftedScore]

theorem shiftedScore_integrable (hp : Law p) (c : Fin n → ℝ) (y : ℝ) :
    Integrable (shiftedScore p c y) := by
  by_contra hn
  exact (gaussianJ_pos hp c y).ne' ((gaussianJ_shifted p c y).trans (integral_undef hn))

theorem scoreDerivative_pos (hp : Law p) (c : Fin n → ℝ) (y t : ℝ) :
    0 < scoreDerivative p c y t := by
  apply Finset.sum_pos _ (Finset.card_pos.mp (support_pos hp))
  intro i _
  exact mul_pos (mul_pos (Finset.prod_pos (fun _ _ => gaussianPhi_pos _))
    (gaussianPDFReal_pos _ _ _ one_ne_zero)) (scoreOmega_pos _)

theorem shiftedScore_deriv (p c : Fin n → ℝ) (t y : ℝ) :
    HasDerivAt (fun v => shiftedScore p c v t) (scoreDerivative p c y t) y := by
  have hd (i : Fin n) (_ : i ∈ positiveSupport p) :
      HasDerivAt (fun v => gaussianPhi (t+v-c i)) (gaussianPDFReal 0 1 (t+y-c i)) y := by
    have ha := ((hasDerivAt_id' y).const_add t).sub_const (c i)
    simpa only [Function.comp_def, mul_one] using (gaussianPhi_deriv (t+y-c i)).comp y ha
  have ht := (HasDerivAt.finset_prod hd).mul_const (gaussianOmega t)
  simpa only [shiftedScore, gaussianK, scoreDerivative, smul_eq_mul, Finset.sum_mul] using ht


theorem scoreDerivative_continuous (p c : Fin n → ℝ) :
    Continuous (fun z : ℝ × ℝ => scoreDerivative p c z.1 z.2) := by
  have hPhi : Continuous gaussianPhi :=
    continuous_iff_continuousAt.mpr fun x => (gaussianPhi_deriv x).continuousAt
  have hPDF : Continuous (gaussianPDFReal 0 1) :=
    continuous_iff_continuousAt.mpr fun x => (standardPDF_deriv x).continuousAt
  have hO : Continuous gaussianOmega :=
    continuous_iff_continuousAt.mpr fun x => (gaussianOmega_deriv x).continuousAt
  have h (i : Fin n) : Continuous (fun z : ℝ × ℝ => z.2 + z.1 - c i) :=
    (continuous_snd.add continuous_fst).sub continuous_const
  unfold scoreDerivative
  apply continuous_finset_sum
  intro i _
  apply Continuous.mul _ (hO.comp continuous_snd)
  apply Continuous.mul _ (hPDF.comp (h i))
  exact continuous_finset_prod _ fun j _ => hPhi.comp (h j)

theorem scoreSumBound_integrable (p c : Fin n → ℝ) (y : ℝ) :
    Integrable (scoreSumBound p c y) :=
  integrable_finset_sum _ fun _ _ => scoreMajorant_integrable _

theorem scoreDerivative_bound (hp : Law p) (c : Fin n → ℝ) (y t v : ℝ)
    (hv : v ∈ Metric.ball y 1) : ‖scoreDerivative p c v t‖ ≤ scoreSumBound p c y t := by
  rw [Real.norm_eq_abs, abs_of_pos (scoreDerivative_pos hp c v t)]
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
  apply Finset.sum_le_sum
  intro i _
  have h : (∏ j ∈ (positiveSupport p).erase i, gaussianPhi (t+v-c j)) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => (gaussianPhi_pos _).le) (fun _ _ => gaussianPhi_le_one _)
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _) h) (scoreOmega_pos t).le)
  rw [add_sub_assoc]
  exact scoreMajorant_bound _ _ _ (by linarith [hv.2])

theorem scoreDerivative_meas (p c : Fin n → ℝ) (y : ℝ) :
    AEStronglyMeasurable (scoreDerivative p c y) volume :=
  ((scoreDerivative_continuous p c).comp
    (continuous_const.prod_mk continuous_id : Continuous (fun t : ℝ => (y,t)))).aestronglyMeasurable


theorem gaussianJ_integral_deriv (hp : Law p) (c : Fin n → ℝ) (y : ℝ) :
    Integrable (scoreDerivative p c y) ∧
      HasDerivAt (gaussianJ p c) (∫ t, scoreDerivative p c y t) y := by
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := shiftedScore p c) (F' := scoreDerivative p c) (bound := scoreSumBound p c y)
    (x₀ := y) (μ := volume) (ε := 1) zero_lt_one
    (Eventually.of_forall fun v => (shiftedScore_integrable hp c v).aestronglyMeasurable)
    (shiftedScore_integrable hp c y) (scoreDerivative_meas p c y)
    (ae_of_all _ (scoreDerivative_bound hp c y)) (scoreSumBound_integrable p c y)
    (ae_of_all _ fun t v _ => shiftedScore_deriv p c t v)
  exact ⟨he.1, he.2.congr_of_eventuallyEq (Eventually.of_forall (gaussianJ_shifted p c))⟩

theorem gaussianJ_deriv_pos (hp : Law p) (c : Fin n → ℝ) (y : ℝ) :
    0 < deriv (gaussianJ p c) y := by
  obtain ⟨hi, hd⟩ := gaussianJ_integral_deriv hp c y
  rw [hd.deriv]
  apply lt_of_le_of_ne (integral_nonneg fun t => (scoreDerivative_pos hp c y t).le)
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg (fun t => (scoreDerivative_pos hp c y t).le)
    hi).mp he.symm
  obtain ⟨t, ht⟩ := hz.exists
  exact (scoreDerivative_pos hp c y t).ne' ht

theorem gaussianJ_differentiable (hp : Law p) (c : Fin n → ℝ) :
    Differentiable ℝ (gaussianJ p c) :=
  fun y => (gaussianJ_integral_deriv hp c y).2.differentiableAt

theorem gaussianJ_strictMono (hp : Law p) (c : Fin n → ℝ) :
    StrictMono (gaussianJ p c) :=
  strictMono_of_deriv_pos (gaussianJ_deriv_pos hp c)

theorem gaussianJ_deriv_continuous (hp : Law p) (c : Fin n → ℝ) :
    Continuous (deriv (gaussianJ p c)) := by
  have he : deriv (gaussianJ p c) = fun v => ∫ t, scoreDerivative p c v t :=
    funext fun v => (gaussianJ_integral_deriv hp c v).2.deriv
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_integral_filter_of_dominated_convergence (F := scoreDerivative p c)
    (scoreSumBound p c y) (Eventually.of_forall (scoreDerivative_meas p c))
    _ (scoreSumBound_integrable p c y)
  · filter_upwards with t
    exact ((scoreDerivative_continuous p c).comp
      (continuous_id.prod_mk continuous_const : Continuous (fun v : ℝ => (v,t)))).continuousAt
  filter_upwards [Metric.ball_mem_nhds y zero_lt_one] with v hv
  exact ae_of_all _ fun t => scoreDerivative_bound hp c y t v hv

end Selection
