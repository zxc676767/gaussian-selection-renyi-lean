import GaussianCurvature
import MillsBarrier

/-! Semiconvexity after translating each factor of the common integral. -/
noncomputable section
open Real MeasureTheory
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {i : Fin n}

def offsetSumV (p v : Fin n → ℝ) (t : ℝ) :=
  ∑ j ∈ positiveSupport p, millsV (t-v j)

theorem fisher_sum_deriv (p v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (gaussianReverseSum p v)
      (offsetSumV p v t - (positiveSupport p).card) t := by
  have hd (j : Fin n) (_ : j ∈ positiveSupport p) :
      HasDerivAt (fun z => gaussianOmega (z-v j)) (millsV (t-v j)-1) t := by
    have hh := (gaussianOmega_deriv (t-v j)).comp t ((hasDerivAt_id' t).sub_const (v j))
    simp only [Function.comp_def, mul_one] at hh
    convert hh using 1
    unfold millsV millsL
    ring
  simpa only [gaussianReverseSum, offsetSumV, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one] using
    (HasDerivAt.sum (A := fun j z => gaussianOmega (z-v j)) hd)

theorem fisher_K_deriv (p v : Fin n → ℝ) (z : ℝ) :
    HasDerivAt (gaussianK p v) (gaussianK p v z * gaussianReverseSum p v z) z := by
  have hh := (shiftedScore_deriv p v 0 z).div_const (gaussianOmega 0)
  rw [scoreDerivative_sum] at hh
  simp only [shiftedScore, zero_add, mul_div_cancel_right₀ _ (gaussianOmega_pos _).ne',
    mul_right_comm (gaussianK p v z) (gaussianOmega 0)] at hh
  exact hh

theorem fisher_sum_le (hi : 0 < p i) {u : ℝ} (hu : v i ≤ u) (z : ℝ) :
    millsV (z-u) ≤ offsetSumV p v z := by
  have hV : StrictMono millsV := strictMono_of_deriv_pos fun t => by
    rw [(millsV_deriv t).deriv]
    exact mul_pos (gaussianOmega_pos _) (millsQ_pos _)
  exact (hV.monotone (sub_le_sub_left hu z)).trans
    (Finset.single_le_sum (f := fun j => millsV (z-v j))
      (fun _ _ => (millsV_pos _).le) (mem_positiveSupport.mpr hi))

theorem fisher_numeric {a N V W : ℝ} (_ha : 0 < a) (hb : a ≤ 1/2)
    (hN : a*N = 1) (hV : V ≤ 1) (hW : V ≤ W) :
    0 ≤ 1-a + a*((W-N)*a) + (1-a)*(V*(a-1)) := by
  have h := mul_nonneg (show 0 ≤ 1-2*a by linarith) (sub_nonneg.mpr hV)
  linarith only [h, mul_le_mul_of_nonneg_left hW (sq_nonneg a), congrArg (a * ·) hN]


def fisherScore (p v : Fin n → ℝ) (a x m t u : ℝ) :=
  (1-a)*(u-x)-m + a*gaussianReverseSum p v (t+a*(u-x)) +
    (1-a)*millsL (t+a*(u-x)-u)

theorem fisher_score_rising (hi : 0 < p i) {x a : ℝ} (hx : v i ≤ x)
    (ha : 0 < a) (hb : a ≤ 1/2) (hN : a * (positiveSupport p).card = 1)
    (m t u : ℝ) (hu : x ≤ u) :
    ∃ w, 0 ≤ w ∧ HasDerivAt (fisherScore p v a x m t) w u := by
  have hu' := (hasDerivAt_id' u).sub_const x
  have hz := (hu'.const_mul a).const_add t
  have hs := (((hu'.const_mul (1-a)).sub_const m).add
    (((fisher_sum_deriv p v (t+a*(u-x))).comp u hz).const_mul a)).add
    (((millsL_deriv _).comp u (hz.sub (hasDerivAt_id' u))).const_mul (1-a))
  simp only [mul_one,Function.comp_def] at hs
  exact ⟨_,fisher_numeric ha hb hN (millsV_lt_one _).le
    (fisher_sum_le hi (hx.trans hu) (t+a*(u-x))), hs⟩

theorem fisher_score_tail (p v : Fin n → ℝ) (x m : ℝ) {a : ℝ}
    (ha : 0 < a) (hb : a ≤ 1/2) :
    ∃ R : ℝ, ∀ t, R ≤ t → 1 ≤ fisherScore p v a x m t x := by
  have h : 0 < 1-a := by linarith
  refine ⟨x+(1+m)/(1-a),fun t ht => ?_⟩
  have hh := (div_le_iff₀ h).mp (show (1+m)/(1-a) ≤ t-x by linarith)
  have he : 0 ≤ gaussianReverseSum p v t := Finset.sum_nonneg fun _ _ => (gaussianOmega_pos _).le
  simp only [fisherScore,sub_self,mul_zero,add_zero,millsL]
  linarith only [hh,mul_pos h (gaussianOmega_pos (t-x)),mul_nonneg ha.le he]

end Selection
