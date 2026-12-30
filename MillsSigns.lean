import MillsBase

/-! A chain of integrating factors for the Gaussian Mills ratio.
All signs follow from first derivatives and exponential tail estimates. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace Selection

theorem left_barrier_pos {f : ℝ → ℝ} (hd : StrictMono f)
    (C : ℝ) (h : ∀ x : ℝ, x ≤ 0 → -exp (x+C) ≤ f x) (t : ℝ) : 0 < f t := by
  by_contra! ht
  let y := t-1
  have hy : f y < 0 := (hd (show y < t by dsimp [y]; linarith)).trans_le ht
  let z := min (min y 0) (log (-f y)-C) - 1
  have hz : z < min (min y 0) (log (-f y)-C) := by dsimp [z]; linarith
  have hm := hz.trans_le (min_le_left _ _)
  have hl := hm.trans_le (min_le_left _ _)
  have he : exp (z+C) < -f y := by
    rw [← log_lt_log_iff (exp_pos _) (neg_pos.mpr hy), log_exp]
    linarith [hz.trans_le (min_le_right _ _)]
  linarith [h z (hm.trans_le (min_le_right _ _)).le, hd hl]

def millsL (x : ℝ) := x + gaussianOmega x
def millsV (x : ℝ) := 1 - millsL x * gaussianOmega x
def millsQ (x : ℝ) := (millsL x)^2 - millsV x

theorem millsL_deriv (x : ℝ) : HasDerivAt millsL (millsV x) x := by
  unfold millsV millsL
  convert (hasDerivAt_id' x).add (gaussianOmega_deriv x) using 1
  ring

theorem millsV_deriv (x : ℝ) : HasDerivAt millsV (gaussianOmega x * millsQ x) x := by
  convert ((millsL_deriv x).mul (gaussianOmega_deriv x)).const_sub 1 using 1
  unfold millsQ millsL
  ring

theorem millsL_factor (x : ℝ) :
    HasDerivAt (fun t => gaussianPhi t * millsL t) (gaussianPhi x) x := by
  convert (gaussianPhi_deriv x).mul (millsL_deriv x) using 1
  rw [← gaussianPhi_mul_omega]
  unfold millsV
  ring

theorem millsL_pos (x : ℝ) : 0 < millsL x := by
  have hm : StrictMono (fun t => gaussianPhi t * millsL t) :=
    strictMono_of_deriv_pos fun t => by
      rw [(millsL_factor t).deriv]
      exact gaussianPhi_pos t
  apply pos_of_mul_pos_right _ (gaussianPhi_pos x).le
  apply left_barrier_pos hm 2 _ x
  intro t _
  have hb := mul_le_mul (show -t ≤ exp (-t) by linarith [add_one_le_exp (-t)])
    (gaussianPhi_exp_bound t) (gaussianPhi_pos t).le (exp_pos _).le
  rw [← exp_add,show -t+(2*t+2) = t+2 by ring] at hb
  unfold millsL
  nlinarith [mul_pos (gaussianPhi_pos t) (gaussianOmega_pos t)]


theorem gaussianOmega_strictAnti : StrictAnti gaussianOmega :=
  strictAnti_of_deriv_neg fun x => by
    rw [(gaussianOmega_deriv x).deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (millsL_pos x)) (gaussianOmega_pos x)

theorem millsV_factor (x : ℝ) :
    HasDerivAt (fun t => gaussianPhi t * millsV t)
      (gaussianPDFReal 0 1 x * (millsL x)^2) x := by
  convert (gaussianPhi_deriv x).mul (millsV_deriv x) using 1
  rw [← gaussianPhi_mul_omega]
  unfold millsQ
  ring

theorem millsPDF_bound (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ exp (2*x + 2 + log (gaussianPDFReal 0 1 0)) := by
  rw [exp_add,exp_log (gaussianPDFReal_pos _ _ _ one_ne_zero)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, zero_pow
    (by decide : (2:ℕ) ≠ 0), neg_zero, zero_div, exp_zero]
  rw [mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [sq_nonneg (x+2)]))
    (by positivity)

theorem millsV_pos (x : ℝ) : 0 < millsV x := by
  have hm : StrictMono (fun t => gaussianPhi t * millsV t) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(millsV_factor t).deriv]
    exact mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (pow_pos (millsL_pos _) _)
  apply pos_of_mul_pos_right _ (gaussianPhi_pos x).le
  apply left_barrier_pos hm (5/2 + log (gaussianPDFReal 0 1 0)) _ x
  intro t ht
  have hle : millsL t ≤ exp (1/2 - t) :=
    (add_le_of_nonpos_left ht).trans (gaussianOmega_left ht)
  have hb := mul_le_mul (millsPDF_bound t) hle (millsL_pos _).le (exp_pos _).le
  rw [← exp_add,show (2*t+2+log (gaussianPDFReal 0 1 0)) + (1/2 - t) =
    t+(5/2 + log (gaussianPDFReal 0 1 0)) by ring, ← gaussianPhi_mul_omega] at hb
  unfold millsV
  linarith [gaussianPhi_pos t]

theorem millsQ_factor (x : ℝ) :
    HasDerivAt (fun t => gaussianPhi t * millsQ t)
      (2 * gaussianPhi x * millsL x * millsV x) x := by
  convert (gaussianPhi_deriv x).mul (((millsL_deriv x).pow 2).sub (millsV_deriv x)) using 1
  rw [← gaussianPhi_mul_omega]
  unfold millsQ
  norm_num
  ring


theorem millsQ_pos (x : ℝ) : 0 < millsQ x := by
  have hm : StrictMono (fun t => gaussianPhi t * millsQ t) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(millsQ_factor t).deriv]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (gaussianPhi_pos t)) (millsL_pos t))
      (millsV_pos t)
  apply pos_of_mul_pos_right _ (gaussianPhi_pos x).le
  apply left_barrier_pos hm 2 _ x
  intro t ht
  have hb := (gaussianPhi_exp_bound t).trans (exp_le_exp.mpr (show 2*t+2 ≤ t+2 by linarith))
  have hv : -1 ≤ millsQ t := by
    unfold millsQ millsV
    nlinarith [mul_pos (millsL_pos t) (gaussianOmega_pos t)]
  linarith [mul_le_mul_of_nonneg_left hv (gaussianPhi_pos t).le]

end Selection
