import Power10Profile
import Power10Moments
import Rank8Scalar

/-! Additional drift from the power of the distribution function.
This estimate requires only *nonnegative* initial drift for a large cutoff.
It uses the quadratic truncation of the exponential in a log-hazard chord. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection

set_option maxHeartbeats 1400000

def power10E (z : ℝ) := 1+z+z^2/2
def power10H (z : ℝ) := power10E (0.38*z)
def power10J (z : ℝ) := 0.85*z*(1+0.19*z)

theorem power10_chord {s t z : ℝ} (hz : 0 ≤ z) (ht : z ≤ t-s) :
    gaussianOmega t * power10E (millsL s*z) ≤ gaussianOmega s := by
  let F := fun u => log (gaussianOmega u)+millsL s*u
  have hd (u : ℝ) : HasDerivAt F (-millsL u+millsL s*1) u :=
    (gaussianOmega_log_deriv u).add ((hasDerivAt_id' u).const_mul _)
  have ha : AntitoneOn F (Ici s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [(hd u).deriv]
    linarith only [millsL_strict.monotone (show s ≤ u from interior_subset hu)]
  have hs : s ≤ t := by linarith only [hz,ht]
  have hv := ha left_mem_Ici (mem_Ici.mpr hs) hs
  unfold F at hv
  have he : power10E (millsL s*z) ≤ exp (millsL s*z) := by
    rcases hz.eq_or_lt with h|h
    · simp [power10E,← h]
    exact (rank_exp_quadratic (mul_pos (millsL_pos s) h)).le
  refine le_trans (mul_le_mul_of_nonneg_left he (gaussianOmega_pos t).le) ?_
  rw [← log_le_log_iff (mul_pos (gaussianOmega_pos t) (exp_pos _)) (gaussianOmega_pos s),
    log_mul (gaussianOmega_pos _).ne' (exp_pos _).ne',log_exp]
  linarith only [hv,mul_le_mul_of_nonneg_left ht (millsL_pos s).le]

theorem power10_drop {W V U s z : ℝ} (hw : 2.3 ≤ W) (hv : 0 ≤ V) (hs : 0 ≤ s)
    (hz : 0 ≤ z) (hh : V * power10E (s*z) ≤ U) (hb : U ≤ W)
    (hu : 1-s^2 ≤ U*s) :
    power10J z ≤ (W-V)*power10H z := by
  rcases le_total 0.38 s with h|h
  · have h1 : power10H z ≤ power10E (s*z) := by
      have h2 := mul_le_mul_of_nonneg_right h hz
      unfold power10H power10E
      linarith only [h2,pow_le_pow_left₀ (show 0 ≤ 0.38*z by positivity) h2 2]
    have h2 := (mul_le_mul_of_nonneg_left h1 hv).trans (hh.trans hb)
    have h3 := mul_le_mul_of_nonneg_right hw
      (show 0 ≤ 0.38*z+(0.38*z)^2/2 by positivity)
    unfold power10H power10E at h2 ⊢
    unfold power10J
    linarith only [h2,h3,hz,sq_nonneg z]
  have h0 : 0 < power10E (s*z) := by unfold power10E; positivity
  have hp : 0 < power10H z := by unfold power10H power10E; positivity
  have h1 : 0.85 ≤ U*s := by linarith only [hu,pow_le_pow_left₀ hs h 2]
  have h2 : 0.85*z*(1+s*z/2) ≤ (W-V)*power10E (s*z) := by
    have hm := mul_le_mul_of_nonneg_right h1 (show 0 ≤ z*(1+s*z/2) by positivity)
    have hn := mul_le_mul_of_nonneg_right hb h0.le
    unfold power10E at hh hn ⊢
    linarith only [hm,hn,hh]
  have he : (1+0.19*z)*power10E (s*z) ≤ (1+s*z/2)*power10H z := by
    unfold power10H power10E
    linear_combination (z/2 + (s+0.38)*z^2/2 + s*0.38*z^3/4) * h
  apply le_of_mul_le_mul_right _ h0
  unfold power10J
  linarith only [mul_le_mul_of_nonneg_right h2 hp.le,
    mul_le_mul_of_nonneg_left he (show 0 ≤ 0.85*z by positivity)]

theorem power10_gain {a t k x : ℝ} (ha : 2.3 ≤ a) (hk : 1 ≤ k)
    (hb : 0 ≤ millsL a-k*gaussianOmega (a-x)) (ht : a ≤ t) :
    power10J (power10X a t) ≤
      (millsL a-k*gaussianOmega (t-x))*power10H (power10X a t) := by
  have h0 : 0 ≤ power10X a t := sub_nonneg.mpr (millsL_strict.monotone ht)
  have h1 : power10X a t ≤ (t-x)-(a-x) := by
    unfold power10X millsL
    linarith only [gaussianOmega_strictAnti.antitone ht]
  have he := mul_le_mul_of_nonneg_left (power10_chord h0 h1) (zero_le_one.trans hk)
  rw [← mul_assoc] at he
  apply power10_drop (ha.trans (lt_add_of_pos_right _ (gaussianOmega_pos _)).le)
    (mul_nonneg (zero_le_one.trans hk) (gaussianOmega_pos _).le) (millsL_pos _).le
    h0 he (sub_nonneg.mp hb)
  have h := millsQ_pos (a-x)
  unfold millsQ millsV at h
  linarith only [h,mul_le_mul_of_nonneg_right hk
    (mul_pos (gaussianOmega_pos (a-x)) (millsL_pos (a-x))).le]

set_option maxHeartbeats 2400000
theorem power10_profile_deriv (x C k t : ℝ) :
    HasDerivAt (power10W x C k)
      (-(power10W x C k t)*(millsL t-k*gaussianOmega (t-x))) t := by
  have he : power10W x C k =
      fun u => C*gaussianOmega u*exp (osc9Z x u*k) := by
    funext u
    rw [power10W,Real.rpow_def_of_pos (gaussianPhi_pos _)]
    rfl
  rw [he]
  convert ((gaussianOmega_deriv t).const_mul C).mul
    (((osc9_zdiff x t).mul_const k).exp) using 1
  unfold millsL
  ring

theorem power10_gain_scalar {z R M P N v r : ℝ} (hz : 0 ≤ z)
    (hR : power10J z ≤ (R-z)*power10H z) (hm : 0 ≤ M)
    (hp : 0 ≤ P) (hn : 0 ≤ N) (hv : v ≤ 1)
    (hb : (z-r+N)*power10H z ≤ z*P*(z*power10H z+power10J z)) :
    M*(z-r) ≤ M*(z*P)*R - M*N*v := by
  have hH : 0 < power10H z := by unfold power10H power10E;positivity
  have hh : z-r+N ≤ z*P*R := by
    apply le_of_mul_le_mul_right _ hH
    linarith only [hb,mul_le_mul_of_nonneg_left hR (mul_nonneg hz hp)]
  linarith only [mul_le_mul_of_nonneg_left hh hm,
    mul_le_mul_of_nonneg_left hv (mul_nonneg hm hn)]

variable {μ : Measure ℝ} {a x C k : ℝ}

theorem Power10Law.gain_test (h : Power10Law μ a (power10W x C k))
    (hc : 0 ≤ C) (hk : 1 ≤ k) (ha : 2.3 ≤ a)
    (hs : 0 ≤ millsL a-k*gaussianOmega (a-x))
    {M P N : ℝ → ℝ} {r : ℝ}
    (hf : Pg9 (fun t => M (power10X a t)*(power10X a t-r)))
    (hd : ∀ z, HasDerivAt (fun u => M u*(u*P u)) (M z*N z) z)
    (hm : ∀ z, 0 ≤ z → 0 ≤ M z)
    (hp : ∀ z, 0 ≤ z → 0 ≤ P z ∧ 0 ≤ N z ∧
      (z-r+N z)*power10H z ≤ z*P z*(z*power10H z+power10J z)) :
    (∫ t, M (power10X a t)*(power10X a t-r) ∂μ) ≤ 0 := by
  let X := power10X a
  have hx (t : ℝ) : HasDerivAt X (millsV t) t := (millsL_deriv t).sub_const _
  have hx' (t : ℝ) (ht : a ≤ t) : 0 ≤ X t := sub_nonneg.mpr (millsL_strict.monotone ht)
  have hw (t : ℝ) : 0 ≤ power10W x C k t :=
    mul_nonneg (mul_nonneg hc (gaussianOmega_pos _).le)
      (Real.rpow_nonneg (gaussianPhi_pos _).le _)
  have hR := power10_profile_deriv x C k
  have hd' (t : ℝ) := (hd (X t)).comp t (hx t)
  obtain ⟨hi,hj⟩ := h.change hf
  rw [hj]
  have hu := continuous_iff_continuousAt.mpr fun t => (hR t).continuousAt
  refine power10_one_sided (hu.mul hf.1) hi (fun t => (hR t).mul (hd' t)) ?_ ?_ ?_
  · simp [X,power10X]
  · exact fun t ht => mul_nonneg (hw t) (mul_nonneg (hm _ (hx' t ht))
      (mul_nonneg (hx' t ht) (hp _ (hx' t ht)).1))
  intro t ht
  obtain ⟨hP,hN,hB⟩ := hp _ (hx' t ht)
  have hX : power10J (X t) ≤ ((millsL t-k*gaussianOmega (t-x))-X t)*power10H (X t) := by
    rw [show (millsL t-k*gaussianOmega (t-x))-X t = millsL a-k*gaussianOmega (t-x)
      by dsimp only [X,power10X];ring]
    exact power10_gain ha hk hs ht
  have hd0 := power10_gain_scalar (hx' t ht) hX (hm _ (hx' t ht)) hP hN
    (millsV_lt_one t).le hB
  change (-(power10W x C k t)*(millsL t-k*gaussianOmega (t-x)))*(M (X t)*(X t*P (X t)))+
      power10W x C k t*(M (X t)*N (X t)*millsV t)+power10W x C k t*(M (X t)*(X t-r)) ≤ 0
  linarith only [mul_le_mul_of_nonneg_left hd0 (hw t)]


theorem power10_gain_1 (z : ℝ) (hz : 0 ≤ z) :
    let P : ℝ → ℝ := fun z => 0.5844-0.3327*z+0.0935*z^2
    let N : ℝ → ℝ := fun z => 1*0.5844-2*0.3327*z+3*0.0935*z^2
    0 ≤ P z ∧ 0 ≤ N z ∧
      (z-0.635+N z)*power10H z ≤ z*P z*(z*power10H z+power10J z) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · linarith only [sq_nonneg (2*0.0935*z-0.3327)]
  · linarith only [sq_nonneg (2*(3*0.0935)*z-2*0.3327)]
  unfold power10J power10H power10E
  have h : 0 ≤ 0.00001999+0.000020009856*z+0.000020111572*z^2+0.000020621632*z^3+
      0.000018816891*z^4+0.000020510034*z^5+0.000019974319*z^6 := by positivity
  linear_combination h + sq_nonneg (0.2249-0.968242*z+0.681419*z^2-0.082041*z^3) +
    mul_nonneg hz (sq_nonneg (0.346588-0.817786*z+0.372018*z^2))

theorem power10_gdiff_1 (z : ℝ) :
    let P : ℝ → ℝ := fun z => 0.5844-0.3327*z+0.0935*z^2
    let N : ℝ → ℝ := fun z => 1*0.5844-2*0.3327*z+3*0.0935*z^2
    let M : ℝ → ℝ := fun _ => 1
    HasDerivAt (fun u => M u*(u*P u)) (M z*N z) z := by
  dsimp only
  have h := hasDerivAt_id' z
  have hP := ((h.const_mul 0.3327).const_sub 0.5844).add ((h.pow 2).const_mul 0.0935)
  convert (hasDerivAt_const z (1 : ℝ)).mul (h.mul hP) using 1
  norm_num
  ring


theorem power10_gain_2 (z : ℝ) (hz : 0 ≤ z) :
    let P : ℝ → ℝ := fun z => 0.4346-0.1793*z+0.036*z^2
    let N : ℝ → ℝ := fun z => 2*0.4346-3*0.1793*z+4*0.036*z^2
    0 ≤ P z ∧ 0 ≤ N z ∧
      (z-1+N z)*power10H z ≤ z*P z*(z*power10H z+power10J z) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · linarith only [sq_nonneg (2*0.036*z-0.1793)]
  · linarith only [sq_nonneg (2*(4*0.036)*z-3*0.1793)]
  unfold power10J power10H power10E
  have h : 0 ≤ 0.000020126775+0.000019082579*z+0.000021624454*z^2+0.000018590437*z^3+
      0.000020464742*z^4+0.000020032959*z^5+0.000019982204*z^6 := by positivity
  linear_combination h + sq_nonneg (0.361635-1.024954*z+0.54908*z^2-0.050786*z^3) +
    mul_nonneg hz (sq_nonneg (0.573501-0.831585*z+0.249599*z^2))

theorem power10_gdiff_2 (z : ℝ) :
    let P : ℝ → ℝ := fun z => 0.4346-0.1793*z+0.036*z^2
    let N : ℝ → ℝ := fun z => 2*0.4346-3*0.1793*z+4*0.036*z^2
    let M : ℝ → ℝ := fun z => z
    HasDerivAt (fun u => M u*(u*P u)) (M z*N z) z := by
  dsimp only
  have h := hasDerivAt_id' z
  have hP := ((h.const_mul 0.1793).const_sub 0.4346).add ((h.pow 2).const_mul 0.036)
  convert h.mul (h.mul hP) using 1
  norm_num
  ring


theorem power10_gain_3 (z : ℝ) (hz : 0 ≤ z) :
    let P : ℝ → ℝ := fun z => 0.3613-0.1222*z+0.0199*z^2
    let N : ℝ → ℝ := fun z => 3*0.3613-4*0.1222*z+5*0.0199*z^2
    0 ≤ P z ∧ 0 ≤ N z ∧
      (z-1.305+N z)*power10H z ≤ z*P z*(z*power10H z+power10J z) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · linarith only [sq_nonneg (2*0.0199*z-0.1222)]
  · linarith only [sq_nonneg (2*(5*0.0199)*z-4*0.1222)]
  unfold power10J power10H power10E
  have h : 0 ≤ 0.000020423519+0.000018848669*z+0.000020325987*z^2+0.000020232042*z^3+
      0.000020084284*z^4+0.000019902199*z^5+0.0000200104*z^6 := by positivity
  linear_combination h + sq_nonneg (0.470191-1.176865*z+0.509818*z^2-0.03764*z^3) +
    mul_nonneg hz (sq_nonneg (0.824319-0.893976*z+0.200779*z^2))

theorem power10_gdiff_3 (z : ℝ) :
    let P : ℝ → ℝ := fun z => 0.3613-0.1222*z+0.0199*z^2
    let N : ℝ → ℝ := fun z => 3*0.3613-4*0.1222*z+5*0.0199*z^2
    let M : ℝ → ℝ := fun z => z^2
    HasDerivAt (fun u => M u*(u*P u)) (M z*N z) z := by
  dsimp only
  have h := hasDerivAt_id' z
  have hP := ((h.const_mul 0.1222).const_sub 0.3613).add ((h.pow 2).const_mul 0.0199)
  convert (h.pow 2).mul (h.mul hP) using 1
  norm_num
  ring

end Selection
