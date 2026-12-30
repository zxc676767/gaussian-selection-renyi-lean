import NearExtremaRegular
import StripDensity

/-! Polynomial growth sufficient for integration of comparison
functions against the normalized tilted law. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


def Gap8Growth (f : ℝ → ℝ) : Prop :=
  ∃ k : ℕ, ∀ᶠ t in atTop, ∀ y : ℝ, |y| ≤ t → |f y| ≤ t^k

theorem gap8_const (a : ℝ) : Gap8Growth (fun _ => a) := by
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop |a|] with t ht _ _
  simpa

theorem gap8_ell : Gap8Growth millsL := by
  refine ⟨2,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht y hy
  rw [abs_of_pos (millsL_pos _)]
  refine le_trans (millsL_strict.monotone ((le_abs_self _).trans hy)) ?_
  unfold millsL
  have hh := gaussianOmega_strictAnti.antitone (show 0 ≤ t by linarith)
  nlinarith only [ht,hh,strong_omega_zero.2]

theorem gap8_q : Gap8Growth millsQ := by
  obtain ⟨k,hk⟩ := gap8_ell
  refine ⟨k*2,?_⟩
  filter_upwards [hk] with t ht y hy
  rw [abs_of_pos (millsQ_pos _),pow_mul]
  have h := ht y hy
  rw [abs_of_pos (millsL_pos _)] at h
  exact (sub_le_self _ (millsV_pos y).le).trans (pow_le_pow_left₀ (millsL_pos _).le h 2)

variable {f g : ℝ → ℝ}

theorem Gap8Growth.add (hf : Gap8Growth f) (hg : Gap8Growth g) :
    Gap8Growth (fun t => f t + g t) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨k+j+1,?_⟩
  filter_upwards [hk,hj,eventually_ge_atTop (2:ℝ)] with t ht ht' h y hy
  have h1 : 1 ≤ t := by linarith
  have h0 : 0 ≤ t := by linarith
  have h2 : |f y| ≤ t^(k+j) :=
    (ht y hy).trans (pow_le_pow_right₀ h1 (by omega))
  have h3 : |g y| ≤ t^(k+j) :=
    (ht' y hy).trans (pow_le_pow_right₀ h1 (by omega))
  rw [pow_succ]
  linarith only [h2,h3,abs_add_le (f y) (g y),mul_le_mul_of_nonneg_left h (pow_nonneg h0 (k+j))]

theorem Gap8Growth.mul (hf : Gap8Growth f) (hg : Gap8Growth g) :
    Gap8Growth (fun t => f t * g t) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨k+j,?_⟩
  filter_upwards [hk,hj] with t ht ht' y hy
  rw [abs_mul,pow_add]
  exact mul_le_mul (ht y hy) (ht' y hy) (abs_nonneg _) ((abs_nonneg _).trans (ht y hy))

theorem Gap8Growth.pow (hf : Gap8Growth f) (d : ℕ) :
    Gap8Growth (fun t => f t ^ d) := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k*d,?_⟩
  filter_upwards [hk] with t ht y hy
  rw [abs_pow,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (ht y hy) _

variable {n : ℕ} {p v : Fin n → ℝ} {x : ℝ}

theorem gap8_density_pos (hp : Law p) (v : Fin n → ℝ) (x t : ℝ) :
    0 < nearDensity p v x t :=
  div_pos (mul_pos (long_K_pos _ _ _) (gaussianOmega_pos _)) (gaussianJ_pos hp _ _)

theorem gap8_vanish (hp : Law p) (h0 : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hf : Gap8Growth f) (y : ℝ → ℝ) (hy : ∀ t, |y t| = |t|) :
    Tendsto (fun t => nearDensity p v x (y t) * f (y t)) atTop (𝓝 0) := by
  obtain ⟨i,hi,hv⟩ := h0
  obtain ⟨k,hk⟩ := hf
  have hl := (stripD_limit 0 k).div_const (gaussianJ p v (-x))
  rw [zero_div] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hk,eventually_ge_atTop (0:ℝ)] with t ht ht0
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (gap8_density_pos hp _ _ _)]
  have he : gaussianPDFReal 0 1 (y t) = stripD 0 t := by
    have hsq : (y t)^2 = t^2 := by rw [← sq_abs,hy,sq_abs]
    simp only [stripD,gaussianPDFReal,sub_zero,zero_sub,even_two.neg_pow,hsq]
  have hh : nearDensity p v x (y t) ≤ stripD 0 t / gaussianJ p v (-x) := by
    unfold nearDensity
    rw [← he,← gaussianPhi_mul_omega]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((gaussianK_le hi v _).trans (gaussianPhi_mono (by rw [hv]; linarith)))
      (gaussianOmega_pos _).le) (gaussianJ_pos hp _ _).le
  rw [mul_div_assoc,mul_comm (t^k)]
  exact mul_le_mul hh (ht _ (by rw [hy,abs_of_nonneg ht0])) (abs_nonneg _)
    ((gap8_density_pos hp _ _ _).le.trans hh)

end Selection
