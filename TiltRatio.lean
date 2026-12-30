import LongWindow
import FisherWeight
import MillsShift
import OmegaRatio

/-! Comparison against a real power of the Gaussian cdf. -/
noncomputable section
open Real MeasureTheory Set
namespace Selection

def tiltR (r t : ℝ) := exp (r*log (gaussianPhi t))

theorem tiltR_pos (r t : ℝ) : 0 < tiltR r t := exp_pos _

theorem tiltR_bound {r : ℝ} (hr : 1 ≤ r) (t : ℝ) : tiltR r t ≤ gaussianPhi t := by
  unfold tiltR
  apply (log_le_log_iff (exp_pos _) (gaussianPhi_pos _)).mp
  rw [log_exp]
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr)
    (log_nonpos (gaussianPhi_pos t).le (gaussianPhi_le_one t))]

theorem tiltR_deriv (r t : ℝ) :
    HasDerivAt (tiltR r) (tiltR r t * (r*gaussianOmega t)) t := by
  exact (((gaussianPhi_deriv t).log (gaussianPhi_pos t).ne').const_mul r).exp

theorem tiltR_cont (r : ℝ) : Continuous (tiltR r) :=
  continuous_iff_continuousAt.mpr fun t => (tiltR_deriv r t).continuousAt

variable {n : ℕ} {p v : Fin n → ℝ}

theorem tiltR_anti (hv : ∀ i, 0 < p i → v i ≤ 0) :
    Antitone (fun t => gaussianReverseSum p v t / gaussianOmega t) := by
  intro a b hab
  simp only [gaussianReverseSum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  rcases (hv i (mem_positiveSupport.mp hi)).eq_or_lt with h|h
  · simp [h,div_self (gaussianOmega_pos _).ne']
  simpa only [omegaRatio,add_zero,sub_eq_add_neg] using
    (omegaRatio_anti (neg_pos.mpr h)).antitone hab

theorem tiltR_cross (hv : ∀ i, 0 < p i → v i ≤ 0) (r : ℝ)
    {J I : ℝ} (hJ : 0 < J) (hI : 0 < I) {a b c : ℝ}
    (hab : a < b) (hbc : b < c)
    (ha : tiltR r a / I < gaussianK p v a / J)
    (hc : tiltR r c / I < gaussianK p v c / J) :
    tiltR r b / I < gaussianK p v b / J := by
  let F := fun t => log (gaussianK p v t / J) - log (tiltR r t / I)
  let D := fun t => gaussianReverseSum p v t - r*gaussianOmega t
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    have hk := long_K_pos p v t
    have hr := tiltR_pos r t
    convert (((fisher_K_deriv p v t).div_const J).log (div_pos hk hJ).ne').sub
      (((tiltR_deriv r t).div_const I).log (div_pos hr hI).ne') using 1
    unfold D
    field_simp
  have hs (t : ℝ) : 0 < F t ↔ tiltR r t / I < gaussianK p v t / J :=
    sub_pos.trans (log_lt_log_iff (div_pos (tiltR_pos _ _) hI) (div_pos (long_K_pos _ _ _) hJ))
  apply (hs b).mp
  by_contra! hh
  obtain ⟨s,h₁,he⟩ := exists_hasDerivAt_eq_slope F D hab
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  obtain ⟨u,h₂,hf⟩ := exists_hasDerivAt_eq_slope F D hbc
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hds : D s < 0 := he.trans_lt (div_neg_of_neg_of_pos
    (sub_neg.mpr (hh.trans_lt ((hs a).mpr ha))) (sub_pos.mpr hab))
  have hdu : 0 < D u := hf.symm.trans_gt (div_pos
    (sub_pos.mpr (hh.trans_lt ((hs c).mpr hc))) (sub_pos.mpr hbc))
  exact (not_lt_of_ge (tiltR_anti hv (h₁.2.trans h₂.1).le))
    (((div_lt_iff₀ (gaussianOmega_pos _)).mpr (sub_neg.mp hds)).trans
      ((lt_div_iff₀ (gaussianOmega_pos _)).mpr (sub_pos.mp hdu)))

end Selection
