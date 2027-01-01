import Shift15Real

noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

theorem shift15_p_left (b : ℝ) : Tendsto (fun x => tri8Prob x b) atBot (𝓝 0) := by
  let F := fun x t : ℝ => gaussianPDFReal 0 1 t * gaussianPhi (t+x) * gaussianPhi (t+b)
  have h (x : ℝ) : Integrable (F x) :=
    tri8_phi_mul (tri8_phi_mul (integrable_gaussianPDFReal 0 1) x) b
  have hb (x t : ℝ) : ‖F x t‖ ≤ gaussianPDFReal 0 1 t := by
    have ht := gaussianPDFReal_nonneg 0 1 t
    have hp := mul_nonneg ht (gaussianPhi_pos (t+x)).le
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp (gaussianPhi_pos _).le)]
    exact (mul_le_of_le_one_right hp (gaussianPhi_le_one _)).trans
      (mul_le_of_le_one_right ht (gaussianPhi_le_one _))
  have ht (t : ℝ) : Tendsto (fun x => F x t) atBot (𝓝 0) := by
    have he : Tendsto (fun x : ℝ => t+x) atBot atBot := by
      apply tendsto_atBot.2
      intro A
      filter_upwards [eventually_le_atBot (A-t)] with x hx
      linarith
    have hl := triad_Phi_bot.comp he
    simpa only [F,Function.comp_def,id_eq,mul_zero,zero_mul] using
      ((hl.const_mul (gaussianPDFReal 0 1 t)).mul_const (gaussianPhi (t+b)))
  have he := tendsto_integral_filter_of_dominated_convergence (F := F)
    (f := fun _ => (0:ℝ)) (gaussianPDFReal 0 1)
    (Eventually.of_forall (fun x => (h x).aestronglyMeasurable))
    (Eventually.of_forall (fun x => ae_of_all _ (hb x)))
    (integrable_gaussianPDFReal 0 1) (ae_of_all _ ht)
  simp only [←tri8_mass_eval,tri8Mass]
  simpa only [integral_zero] using he

theorem shift15_e_left (b : ℝ) : Tendsto (fun x => tri8Weight b x) atBot (𝓝 0) := by
  have ha : Tendsto (fun x : ℝ => 2*x-b) atBot atBot := by
    apply tendsto_atBot.2
    intro A
    filter_upwards [eventually_le_atBot ((A+b)/2)] with x hx
    linarith
  have ht : Tendsto (fun x : ℝ => (2*x-b)/√6) atBot atBot :=
    ha.atBot_div_const (by positivity)
  have hl := triad_Phi_bot.comp ht
  simpa only [Function.comp_def,zero_div,mul_zero,tri8Weight] using
    ((hl.div_const (2*√π)).const_mul (exp (-(b^2)/4)))

theorem shift15_mono {x a : ℝ} (h : x ≤ a) (b : ℝ) :
    shift15M x b ≤ shift15M a b ∧
      -(a/2)+shift15M a b ≤ -(x/2)+shift15M x b := by
  let X := (2*b-x)/√6
  let A := (2*b-a)/√6
  have ha : A ≤ X := div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨div_le_div_of_nonneg_right (gaussianOmega_strictAnti.antitone ha)
    (by positivity),?_⟩
  have hv : (A+gaussianOmega A)/√6 ≤ (X+gaussianOmega X)/√6 :=
    div_le_div_of_nonneg_right (millsL_strict.monotone ha) (by positivity)
  unfold shift15M
  rw [add_div,add_div] at hv
  dsimp only [A,X] at hv
  simp only [div_div,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 6)] at hv
  linarith only [hv,h]

end Selection