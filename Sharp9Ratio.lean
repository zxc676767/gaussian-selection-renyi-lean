import NearAnchor
import TiltMean

/-! A strict likelihood-ratio comparison in the common hazard coordinate. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

variable {q w : Fin k → ℝ}

theorem sharp9_strict (hp : Law p) (hq : Law q)
    (hr : StrictMono (fun t => nearDensity q w y t / nearDensity p v x t)) :
    gaussianM p v x < gaussianM q w y := by
  let P := nearDensity p v x
  let Q := nearDensity q w y
  let m := gaussianM p v x
  let a := millsX m
  let b := Q a / P a
  have hp0 (t) : 0 < P t :=
    div_pos (mul_pos (long_K_pos _ _ _) (gaussianOmega_pos _)) (gaussianJ_pos hp _ _)
  have hma : millsL a = m := millsL_x (gaussianM_pos hp v x)
  let F := fun t => (Q t * millsL t - m * Q t) - b * (P t * millsL t - m * P t)
  have he (t) : F t = (Q t-b*P t)*(millsL t-m) := by unfold F; ring
  have hpos (t) (ht : a < t) : 0 < F t := by
    rw [he]
    exact mul_pos (sub_pos.mpr ((lt_div_iff₀ (hp0 t)).mp (hr ht)))
      (sub_pos.mpr (hma.symm.trans_lt (millsL_strict ht)))
  have hn (t) : 0 ≤ F t := by
    rcases lt_or_ge a t with h|h
    · exact (hpos t h).le
    rw [he]
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr ((div_le_iff₀ (hp0 t)).mp (hr.monotone h)))
      (sub_nonpos.mpr ((millsL_strict.monotone h).trans_eq hma))
  have hc {l : ℕ} (p v : Fin l → ℝ) (x : ℝ) : Continuous (nearDensity p v x) := by
    have hK : Continuous (gaussianK p v) :=
      continuous_iff_continuousAt.mpr fun t => (fisher_K_deriv p v t).continuousAt
    have hΩ : Continuous gaussianOmega :=
      continuous_iff_continuousAt.mpr fun t => (gaussianOmega_deriv t).continuousAt
    exact ((hK.comp (continuous_id.sub continuous_const)).mul hΩ).div_const _
  have hp1 : Continuous P := hc p v x
  have hq1 : Continuous Q := hc q w y
  have hl : Continuous millsL :=
    continuous_iff_continuousAt.mpr fun t => (millsL_deriv t).continuousAt
  have hf : Continuous F := by unfold F; fun_prop
  obtain ⟨hP,eP⟩ := near_mass hp v x
  obtain ⟨hQ,eQ⟩ := near_mass hq w y
  obtain ⟨hPm,ePm⟩ := near_first hp v x
  obtain ⟨hQm,eQm⟩ := near_first hq w y
  have hpp := hPm.sub' (hP.const_mul m)
  have hqq := hQm.sub' (hQ.const_mul m)
  have hf' : Integrable F := hqq.sub (hpp.const_mul b)
  have h := integral_pos_of_integrable_nonneg_nonzero hf hf' hn
    (hpos (a+1) (lt_add_one _)).ne'
  unfold F P Q at h
  rw [integral_sub hqq (hpp.const_mul b),integral_mul_left,integral_sub hQm (hQ.const_mul m),
    integral_sub hPm (hP.const_mul m),integral_mul_left,integral_mul_left,eQm,ePm,eP,eQ] at h
  unfold m at h
  simpa only [mul_one,sub_self,mul_zero,sub_zero,sub_pos] using h

theorem sharp9_order (hp : Law p) (hq : Law q)
    (hr : ∀ t, gaussianReverseSum p v (t-x) < gaussianReverseSum q w (t-y)) :
    gaussianM p v x < gaussianM q w y := by
  apply sharp9_strict hp hq
  let F := fun t => log (gaussianK q w (t-y)) - log (gaussianK p v (t-x))
  have hF (t) : HasDerivAt F
      (gaussianReverseSum q w (t-y) - gaussianReverseSum p v (t-x)) t := by
    simpa only [F,sub_eq_add_neg,add_comm] using
      (tilt_shift_log q w (-y) t).sub (tilt_shift_log p v (-x) t)
  have hm : StrictMono F := strictMono_of_deriv_pos fun t => by
    rw [(hF t).deriv]
    exact sub_pos.mpr (hr t)
  have he (t) : nearDensity q w y t / nearDensity p v x t =
      exp (F t)*(gaussianJ p v (-x)/gaussianJ q w (-y)) := by
    unfold F
    rw [exp_sub,exp_log (long_K_pos _ _ _),exp_log (long_K_pos _ _ _)]
    unfold nearDensity
    field_simp [(gaussianOmega_pos t).ne',(long_K_pos p v _).ne',
      (gaussianJ_pos hp v _).ne',(gaussianJ_pos hq w _).ne']
    ring
  intro a b hab
  dsimp only
  rw [he,he]
  exact mul_lt_mul_of_pos_right (exp_strictMono (hm hab))
    (div_pos (gaussianJ_pos hp v _) (gaussianJ_pos hq w _))

end Selection
