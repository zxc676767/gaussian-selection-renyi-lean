import ThresholdOdds
import ThresholdTail
import SharpLarge

noncomputable section
open Real Selection Set
namespace SharpGap

theorem gaussian_odds_derivative {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 9/2) :
    deriv cubic d ≤ deriv logOdds d := by
  have hr : d/√2 ≤ 16/5 := by
    rw [div_le_iff₀ (by positivity : 0 < √(2:ℝ))]
    have hl : (45/32:ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
    linarith
  have hp := omega_pair_lb _ (gaussian_product_bound (div_nonneg hd (by positivity)) hr)
  rw [(logOdds_d _).deriv,(cubic_d _).deriv, ← ga_scale,
    div_mul_eq_mul_div, show 11*d^2/200 = zo (d/√2) by
      rw [zo, div_pow, sq_sqrt (by norm_num)]; ring]
  exact div_le_div_of_nonneg_right hp (by positivity)

theorem gaussian_odds_cubic {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 9/2) :
    cubic d ≤ logOdds d := by
  have h (x : ℝ) : HasDerivAt (fun t => logOdds t - cubic t)
      (deriv logOdds x - deriv cubic x) x :=
    (logOdds_d x).differentiableAt.hasDerivAt.sub (cubic_d x).differentiableAt.hasDerivAt
  have hm : MonotoneOn (fun t => logOdds t - cubic t) (Icc 0 (9/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (h x).continuousAt.continuousWithinAt)
      (fun x _ => (h x).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' : x ∈ Icc (0:ℝ) (9/2) := interior_subset hx
    rw [(h x).deriv]
    exact sub_nonneg.mpr (gaussian_odds_derivative hx'.1 hx'.2)
  have hb := hm (show (0:ℝ) ∈ Icc 0 (9/2) by norm_num) ⟨hd,hu⟩ hd
  have h0 : logOdds 0 - cubic 0 = 0 := by norm_num [logOdds, cubic, phi_zero]
  exact sub_nonneg.mp (h0.symm.trans_le hb)

theorem gaussian_odds_long {d : ℝ} (hd : 9/2 ≤ d) :
    8/5 / (23/100) + (d^2-(9/2)^2)/4 ≤ logOdds d := by
  have h := cubic_to_scaled (d := 9/2)
    (s := (2/√π)*(1+11*(9/2)^2/600)) le_rfl
  have hb := gaussian_odds_cubic (d := 9/2) (by norm_num) le_rfl
  unfold cubic at hb
  unfold lowerT at h
  linarith [logOdds_tail hd]

def gaussianOddsRate (d : ℝ) :=
  if d = 0 then 2/√π else logOdds d / d

theorem gaussian_outergap {d e s : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hde : 9/2 ≤ d+e) (h : gaussianOddsRate d ≤ s) :
    fall e ((23/100)*(s+d/2+e/2)) < rise d ((23/100)*s) := by
  apply outergap hd he hde
  · intro hu
    rcases hd.eq_or_lt with hz|hp
    · subst d
      simpa [gaussianOddsRate] using h
    rw [gaussianOddsRate, if_neg hp.ne'] at h
    apply le_trans _ h
    rw [le_div_iff₀ hp]
    have hc := gaussian_odds_cubic hd hu
    unfold cubic at hc
    linarith
  intro hl
  have hp : 0 < d := by linarith
  rw [gaussianOddsRate, if_neg hp.ne', div_le_iff₀ hp] at h
  rw [mul_comm d s]
  exact (gaussian_odds_long hl).trans h

end SharpGap
