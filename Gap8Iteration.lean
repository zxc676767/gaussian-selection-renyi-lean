import Gap8Drift
import Gap8Tail

/-! Iterating mode estimates to reach scores above twelve. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {x z m : ℝ}

theorem gap8_mid_square {r d k : ℝ} (hr : 0 < r) (hc : d + r*d^2/2 ≤ r)
    (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hz : gaussianReverseSum p v (z-x) = millsL z) (hle : r ≤ millsL (z-x))
    (hk : k + 1/2 ≤ d*millsL z) :
    Gap8Bound p v x (fun t => k*(millsL t-millsL z)^2-1) := by
  let a := fun t => millsL t - millsL z
  have ha : Continuous a := gap8_l_cont.sub continuous_const
  have hg : Gap8Growth a := gap8_center_growth z
  refine gap8_neg (d := fun t => (1+3/2*(a t)^2)*millsV t) (hg.add ((gap8_const (1/2)).mul (hg.pow 3)))
    ((continuous_const.add (continuous_const.mul (ha.pow 2))).mul gap8_v_cont) ?_ ?_
  · intro t
    have h1 : HasDerivAt a (millsV t) t := (millsL_deriv t).sub_const _
    convert h1.add ((h1.pow 3).const_mul (1/2)) using 1
    push_cast
    ring
  intro t
  dsimp only [a]
  have hh := gap8_drift_general hr hc hv hz hle t
  dsimp only at hh
  linarith only [hh,sq_nonneg ((millsL t-millsL z)^2),mul_le_mul_of_nonneg_right hk (sq_nonneg (millsL t-millsL z)),
    mul_le_mul_of_nonneg_left (millsV_lt_one t).le
      (show 0 ≤ 1+3/2*(millsL t-millsL z)^2 by positivity)]

theorem gap8_mid_fourth (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hz : gaussianReverseSum p v (z-x) = millsL z) (hle : 1 ≤ millsL (z-x))
    (hm : 12 ≤ m) (hd : m-millsL z ≤ 1/2) :
    Gap8Bound p v x (fun t => m/2*(millsL t-millsL z)^4-3*(millsL t-millsL z)^2) := by
  let a := fun t => millsL t - millsL z
  have ha : Continuous a := gap8_l_cont.sub continuous_const
  have hg : Gap8Growth a := gap8_center_growth z
  refine gap8_neg (d := fun t => (3*(a t)^2+5/2*(a t)^4)*millsV t)
    ((hg.pow 3).add ((gap8_const (1/2)).mul (hg.pow 5))) (((continuous_const.mul (ha.pow 2)).add
      (continuous_const.mul (ha.pow 4))).mul gap8_v_cont) ?_ ?_
  · intro t
    have h1 : HasDerivAt a (millsV t) t := (millsL_deriv t).sub_const _
    convert (h1.pow 3).add ((h1.pow 5).const_mul (1/2)) using 1
    push_cast
    ring
  intro t
  dsimp only [a]
  have hh := gap8_drift_general zero_lt_one (d := 18/25) (by norm_num) hv hz hle t
  dsimp only at hh
  have hA : m/2+3/2 ≤ 18/25*millsL z := by linarith only [hm,hd]
  linarith only [sq_nonneg ((millsL t-millsL z)^3),mul_le_mul_of_nonneg_right hh (sq_nonneg (millsL t-millsL z)),
    mul_le_mul_of_nonneg_right hA (show 0 ≤ (millsL t-millsL z)^4 by positivity),
    mul_le_mul_of_nonneg_left (millsV_lt_one t).le
      (show 0 ≤ 3*(millsL t-millsL z)^2+5/2*(millsL t-millsL z)^4 by positivity)]


theorem gap8_mid_mode (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (he : m = gaussianM p v x) (hm : 12 ≤ m) (hy : 5/4 ≤ m-x) (hz0 : 0 ≤ z)
    (hz : gaussianReverseSum p v (z-x) = millsL z) :
    1 ≤ millsL (z-x) ∧ m-millsL z ≤ 1/2 := by
  have hd := gap8_distance_one hp ht hx hz
  rw [← he] at hd
  have hz2 : 2 ≤ z := by
    unfold millsL at hd
    linarith only [hm,hd,gaussianOmega_strictAnti.antitone hz0,strong_omega_zero.2]
  have hw := (gaussianOmega_strictAnti.antitone hz2).trans_lt moment_short_two
  have hl : 3/4 ≤ millsL (z-x) := by
    apply le_trans _ (millsL_strict.monotone (show 0 ≤ z-x by unfold millsL at hd; linarith only [hy,hd,hw]))
    rw [millsL,zero_add]
    linarith only [strong_omega_zero.1]
  have hs := gap8_mid_square (d := 3/5) (k := 6) (by norm_num) (by norm_num)
    hv hz hl (by linarith only [hd,hm])
  have hh := gap8_distance hp ht hx (by norm_num) hs
  rw [← he] at hh
  have hd' : m-millsL z ≤ 5/12 := by
    linarith only [hh,sq_nonneg (m-millsL z-5/12)]
  refine ⟨gap8_floor.trans (millsL_strict.monotone ?_),by linarith only [hd']⟩
  unfold millsL at hd'
  linarith only [hy,hd',hw]

end Selection
