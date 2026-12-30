import Gap8Center
import Gap8Mode

/-! Quadratic and quartic estimates by explicit test functions. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {x z m : ℝ}

theorem gap8_neg {f a d : ℝ → ℝ} (hg : Gap8Growth a) (hc : Continuous d)
    (he : ∀ t, HasDerivAt a (d t) t)
    (hb : ∀ t, f t ≤ a t*(millsL t-gaussianReverseSum p v (t-x)) - d t) :
    Gap8Bound p v x f := by
  refine ⟨fun t => (-1:ℝ)*a t,fun t => (-1:ℝ)*d t,(gap8_const _).mul hg,
    continuous_const.mul hc,fun t => (he t).const_mul _,?_⟩
  intro t
  dsimp only
  linarith only [hb t]

theorem gap8_distance_one (hp : Law p) (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hz : gaussianReverseSum p v (z-x) = millsL z) :
    gaussianM p v x - millsL z ≤ 1 := by
  have hb : Gap8Bound p v x (fun t => 1*(millsL t-millsL z)^2-1) := by
    refine gap8_neg (gap8_center_growth z) gap8_v_cont (fun t => (millsL_deriv t).sub_const _) ?_
    intro t
    dsimp only
    linarith only [gap8_center hz t,millsV_lt_one t]
  have hh := gap8_distance hp ht hx zero_le_one hb
  nlinarith only [hh,sq_nonneg (gaussianM p v x-millsL z-1)]

theorem gap8_mode_value (hz : 0 ≤ z) (hm : 64 ≤ m)
    (hx : 5/4 ≤ m-x) (hd : m-millsL z ≤ 1) :
    1/2 ≤ millsL (z-x) := by
  have hz2 : 2 ≤ z := by
    unfold millsL at hd
    linarith only [hm,hd,gaussianOmega_strictAnti.antitone hz,strong_omega_zero.2]
  have hl : 0 ≤ z-x := by
    unfold millsL at hd
    linarith only [hx,hd,gaussianOmega_strictAnti.antitone hz2,moment_short_two]
  apply le_trans _ (millsL_strict.monotone hl)
  rw [millsL,zero_add]
  linarith only [strong_omega_zero.1]

theorem gap8_square (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hz : gaussianReverseSum p v (z-x) = millsL z) (hle : 1/2 ≤ millsL (z-x))
    (hm : 64 ≤ m) (hd : m-millsL z ≤ 1) :
    Gap8Bound p v x (fun t => m/4*(millsL t-millsL z)^2-1) := by
  let a := fun t => millsL t - millsL z
  have ha : Continuous a := gap8_l_cont.sub continuous_const
  have hg : Gap8Growth a := gap8_center_growth z
  refine gap8_neg (d := fun t => (1+3*(a t)^2)*millsV t) (hg.add (hg.pow 3))
    ((continuous_const.add (continuous_const.mul (ha.pow 2))).mul gap8_v_cont) ?_ ?_
  · intro t
    have h1 : HasDerivAt a (millsV t) t := (millsL_deriv t).sub_const _
    convert h1.add (h1.pow 3) using 1
    push_cast
    ring
  intro t
  dsimp only [a]
  have hh := gap8_drift hv hz hle t
  dsimp only at hh
  have hA : m/4+3 ≤ millsL z/3 := by linarith only [hm,hd]
  linarith only [hh,mul_le_mul_of_nonneg_right hA (sq_nonneg (millsL t-millsL z)),
    mul_le_mul_of_nonneg_left (millsV_lt_one t).le
      (show 0 ≤ 1+3*(millsL t-millsL z)^2 by positivity)]

theorem gap8_fourth (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hz : gaussianReverseSum p v (z-x) = millsL z) (hle : 1/2 ≤ millsL (z-x))
    (hm : 64 ≤ m) (hd : m-millsL z ≤ 1) :
    Gap8Bound p v x (fun t => m/4*(millsL t-millsL z)^4-3*(millsL t-millsL z)^2) := by
  let a := fun t => millsL t - millsL z
  have ha : Continuous a := gap8_l_cont.sub continuous_const
  have hg : Gap8Growth a := gap8_center_growth z
  refine gap8_neg (d := fun t => (3*(a t)^2+5*(a t)^4)*millsV t)
    ((hg.pow 3).add (hg.pow 5)) (((continuous_const.mul (ha.pow 2)).add
      (continuous_const.mul (ha.pow 4))).mul gap8_v_cont) ?_ ?_
  · intro t
    have h1 : HasDerivAt a (millsV t) t := (millsL_deriv t).sub_const _
    convert (h1.pow 3).add (h1.pow 5) using 1
    push_cast
    ring
  intro t
  dsimp only [a]
  have hh := gap8_drift hv hz hle t
  dsimp only at hh
  have hA : m/4+5 ≤ millsL z/3 := by linarith only [hm,hd]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (millsL t-millsL z)),
    mul_le_mul_of_nonneg_right hA (show 0 ≤ (millsL t-millsL z)^4 by positivity),
    mul_le_mul_of_nonneg_left (millsV_lt_one t).le
      (show 0 ≤ 3*(millsL t-millsL z)^2+5*(millsL t-millsL z)^4 by positivity)]

end Selection
