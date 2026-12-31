import Orbit11Ray

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory ProbabilityTheory
variable {k l m : ℕ} {u v d t : ℝ}

def orbit11F (k l m : ℕ) (u v d t : ℝ) :=
  orbit11D k l m u d (t-v*d) * gaussianOmega t

theorem orbit11F_integral (k l m : ℕ) (u v d : ℝ) :
    orbit11J k l m u d (-(v*d)) = ∫ t, orbit11F k l m u v d t := by
  unfold orbit11J
  conv_lhs => rw [← integral_sub_right_eq_self _ (v*d)]
  simp only [orbit11F,sub_neg_eq_add,sub_add_cancel]

theorem orbit11F_pos (k l m : ℕ) (u v d t : ℝ) :
    0 < orbit11F k l m u v d t := by
  unfold orbit11F orbit11D
  exact mul_pos (mul_pos (mul_pos (pow_pos (gaussianPhi_pos _) _)
    (pow_pos (gaussianPhi_pos _) _)) (pow_pos (gaussianPhi_pos _) _)) (gaussianOmega_pos _)

theorem orbit11F_cont (k l m : ℕ) (u v d : ℝ) :
    Continuous (orbit11F k l m u v d) := by
  have h₁ : Continuous gaussianPhi := continuous_iff_continuousAt.mpr
    fun t => (gaussianPhi_deriv t).continuousAt
  have h₂ : Continuous gaussianOmega := continuous_iff_continuousAt.mpr
    fun t => ((standardPDF_deriv t).continuousAt.div
      (gaussianPhi_deriv t).continuousAt (gaussianPhi_pos t).ne')
  unfold orbit11F orbit11D
  fun_prop

theorem orbit11F_cont_d (k l m : ℕ) (u v t : ℝ) :
    Continuous (fun d => orbit11F k l m u v d t) := by
  have h : Continuous gaussianPhi := continuous_iff_continuousAt.mpr
    fun t => (gaussianPhi_deriv t).continuousAt
  unfold orbit11F orbit11D
  fun_prop

theorem orbit11F_le (hk : 0 < k) (l m : ℕ) (u v d t : ℝ) :
    orbit11F k l m u v d t ≤ gaussianPhi (t-v*d) * gaussianOmega t := by
  refine mul_le_mul_of_nonneg_right ?_ (gaussianOmega_pos _).le
  unfold orbit11D
  have hp (w : ℝ) (n : ℕ) : gaussianPhi w ^ n ≤ 1 :=
    pow_le_one₀ (gaussianPhi_pos _).le (gaussianPhi_le_one _)
  have h₁ : gaussianPhi (t-v*d)^k ≤ gaussianPhi (t-v*d) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ]
    exact mul_le_of_le_one_left (gaussianPhi_pos _).le (hp _ _)
  exact (mul_le_of_le_one_right
    (mul_nonneg (pow_nonneg (gaussianPhi_pos _).le _) (pow_nonneg (gaussianPhi_pos _).le _))
    (hp _ _)).trans ((mul_le_of_le_one_right (pow_nonneg (gaussianPhi_pos _).le _) (hp _ _)).trans h₁)

theorem orbit11F_dom (hk : 0 < k) (l m : ℕ) (u : ℝ) (hv : 0 ≤ v) (hd : 0 ≤ d) (t : ℝ) :
    ‖orbit11F k l m u v d t‖ ≤ gaussianPDFReal 0 1 t := by
  rw [Real.norm_of_nonneg (orbit11F_pos _ _ _ _ _ _ _).le]
  refine (orbit11F_le hk l m u v d t).trans
    ((mul_le_mul_of_nonneg_right (gaussianPhi_mono (sub_le_self t (mul_nonneg hv hd)))
      (gaussianOmega_pos _).le).trans_eq ?_)
  rw [gaussianOmega,mul_div_cancel₀ _ (gaussianPhi_pos _).ne']

theorem orbit11F_int (hk : 0 < k) (l m : ℕ) (u : ℝ) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    Integrable (orbit11F k l m u v d) :=
  (integrable_gaussianPDFReal 0 1).mono'
    (orbit11F_cont _ _ _ _ _ _).aestronglyMeasurable
    (ae_of_all _ (orbit11F_dom hk l m u hv hd))

theorem orbit11J_cont (hk : 0 < k) (l m : ℕ) (u : ℝ) (hv : 0 ≤ v) :
    ContinuousOn (fun d => orbit11J k l m u d (-(v*d))) (Ici 0) := by
  have H : Continuous (fun d => ∫ t, orbit11F k l m u v (max 0 d) t) := by
    exact continuous_of_dominated
      (fun _ => (orbit11F_cont _ _ _ _ _ _).aestronglyMeasurable)
      (fun d => ae_of_all _ (orbit11F_dom hk l m u hv (le_max_left 0 d)))
      (integrable_gaussianPDFReal 0 1)
      (ae_of_all _ (fun t => (orbit11F_cont_d _ _ _ _ _ t).comp (continuous_const.max continuous_id)))
  apply H.continuousOn.congr
  intro d hd
  change orbit11J k l m u d (-(v*d)) = ∫ t, orbit11F k l m u v (max 0 d) t
  rw [max_eq_right (show 0 ≤ d from hd),orbit11F_integral]

theorem orbit11F_limit (hk : 0 < k) (l m : ℕ) (u : ℝ) (hv : 0 < v) (t : ℝ) :
    Tendsto (fun d => orbit11F k l m u v d t) atTop (𝓝 0) := by
  have ht : Tendsto (fun d => 2*(t-v*d)+2) atTop atBot := by
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [eventually_ge_atTop ((t+1-b/2)/v)] with d hd
    have h := (div_le_iff₀ hv).mp hd
    linarith only [h]
  have ho := (Real.tendsto_exp_atBot.comp ht).mul_const (gaussianOmega t)
  rw [zero_mul] at ho
  refine squeeze_zero (fun d => (orbit11F_pos _ _ _ _ _ _ _).le) (fun d => ?_) ho
  exact (orbit11F_le hk l m u v d t).trans (mul_le_mul_of_nonneg_right
    (gaussianPhi_exp_bound _) (gaussianOmega_pos _).le)

theorem orbit11J_limit (hk : 0 < k) (l m : ℕ) (u : ℝ) (hv : 0 < v) :
    Tendsto (fun d => orbit11J k l m u d (-(v*d))) atTop (𝓝 0) := by
  simp only [orbit11F_integral]
  have H := tendsto_integral_filter_of_dominated_convergence (F := orbit11F k l m u v)
    (f := fun _ => (0:ℝ)) (gaussianPDFReal 0 1)
    (Eventually.of_forall (fun _ => (orbit11F_cont _ _ _ _ _ _).aestronglyMeasurable))
    ((eventually_ge_atTop 0).mono (fun _ hd => ae_of_all _ (orbit11F_dom hk l m u hv.le hd)))
    (integrable_gaussianPDFReal 0 1) (ae_of_all _ (orbit11F_limit hk l m u hv))
  simpa using H

end Selection
