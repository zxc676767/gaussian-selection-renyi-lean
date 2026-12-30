import TiltOffsets
import TiltRatio
import DualPoint
import MillsTailIntegral

/-! A measurable rate below the four-label envelope gives a reference
distribution by integration of the reverse hazard. This proof uses no
differentiability at jumps of a staircase. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace Selection

def MomentZoneRate (r : ℝ → ℝ) : Prop :=
  Monotone r ∧ (∀ t, 3 ≤ r t) ∧ ∀ t, r t ≤ tiltEnv t

def momentZoneG (r : ℝ → ℝ) (t : ℝ) :=
  exp (-(∫ s in Ioi t, r s * gaussianOmega s))

theorem momentZoneG_pos (r : ℝ → ℝ) (t : ℝ) : 0 < momentZoneG r t := exp_pos _

theorem momentZoneEnv_cap (t : ℝ) : tiltEnv t ≤ 4 := by
  apply (tiltEnv_le t (le_refl 0)).trans
  rw [tiltPair,div_le_iff₀ (gaussianOmega_pos t),sub_zero,mul_zero,add_zero]
  exact le_of_eq (by ring)

variable {r : ℝ → ℝ}

theorem momentZoneRate_pos (hr : MomentZoneRate r) (t : ℝ) :
    0 < r t * gaussianOmega t :=
  mul_pos (by linarith only [hr.2.1 t]) (gaussianOmega_pos t)

theorem momentZoneRate_int (hr : MomentZoneRate r) (t : ℝ) :
    IntegrableOn (fun s => r s * gaussianOmega s) (Ioi t) := by
  have hw : Continuous gaussianOmega :=
    continuous_iff_continuousAt.mpr fun s => (gaussianOmega_deriv s).continuousAt
  have hi : IntegrableOn gaussianOmega (Ioi t) := by
    simpa only [sub_zero] using mills_tail_integrable t 0
  refine (hi.const_mul (4:ℝ)).mono' (hr.1.measurable.mul hw.measurable).aestronglyMeasurable ?_
  filter_upwards with s
  rw [norm_of_nonneg (momentZoneRate_pos hr s).le]
  exact mul_le_mul_of_nonneg_right ((hr.2.2 s).trans (momentZoneEnv_cap s))
    (gaussianOmega_pos s).le

theorem momentZoneG_mono (hr : MomentZoneRate r) : Monotone (momentZoneG r) := by
  intro a b hab
  exact exp_le_exp.mpr (neg_le_neg (setIntegral_mono_set (momentZoneRate_int hr a)
    (ae_of_all _ (fun s => (momentZoneRate_pos hr s).le))
    (ae_of_all _ (fun _ h => Ioi_subset_Ioi hab h))))

theorem momentZoneG_le (hr : MomentZoneRate r) (t : ℝ) :
    momentZoneG r t ≤ tiltR 3 t := by
  have hi : IntegrableOn gaussianOmega (Ioi t) := by
    simpa only [sub_zero] using mills_tail_integrable t 0
  have he : (∫ s in Ioi t, gaussianOmega s) = -log (gaussianPhi t) := by
    simpa only [sub_zero] using mills_tail_integral t 0
  have h : (∫ s in Ioi t, 3 * gaussianOmega s) ≤
      ∫ s in Ioi t, r s * gaussianOmega s :=
    integral_mono (hi.const_mul 3) (momentZoneRate_int hr t)
      (fun s => mul_le_mul_of_nonneg_right (hr.2.1 s) (gaussianOmega_pos s).le)
  rw [integral_mul_left,he] at h
  apply exp_le_exp.mpr
  linarith only [h]

variable {n : ℕ} {p v : Fin n → ℝ}

theorem momentZone_log_tail (p v : Fin n → ℝ) (z a : ℝ) :
    IntegrableOn (fun t => gaussianReverseSum p v (z+t)) (Ioi a) ∧
    (∫ t in Ioi a, gaussianReverseSum p v (z+t)) = -log (gaussianK p v (z+a)) := by
  have hi (i : Fin n) (_ : i ∈ positiveSupport p) :
      IntegrableOn (fun t => gaussianOmega (z+t-v i)) (Ioi a) := by
    simp_rw [show ∀ t, z+t-v i = t-(v i-z) by intro t; ring]
    exact mills_tail_integrable _ _
  refine ⟨integrable_finset_sum _ hi,?_⟩
  unfold gaussianReverseSum
  rw [integral_finset_sum _ hi,← dual_log_product]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [show ∀ t, z+t-v i = t-(v i-z) by intro t; ring]
  exact mills_tail_integral _ _

theorem momentZone_ratio (hr : MomentZoneRate r) {z : ℝ}
    (henv : ∀ t, tiltEnv t * gaussianOmega t ≤
      deriv (fun x => log (gaussianK p v (z+x))) t) :
    Monotone (fun t => gaussianK p v (z+t) / momentZoneG r t) := by
  let f := fun t => gaussianReverseSum p v (z+t) - r t * gaussianOmega t
  have hf (t : ℝ) : 0 ≤ f t := by
    have h := henv t
    rw [(tilt_shift_log p v z t).deriv] at h
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (hr.2.2 t)
      (gaussianOmega_pos t).le).trans h)
  have he (a : ℝ) : log (gaussianK p v (z+a) / momentZoneG r a) =
      -(∫ t in Ioi a, f t) := by
    obtain ⟨hi,he⟩ := momentZone_log_tail p v z a
    unfold f
    rw [log_div (long_K_pos p v _).ne' (momentZoneG_pos r _).ne',
      integral_sub hi (momentZoneRate_int hr a),he,momentZoneG,log_exp]
    ring
  intro a b hab
  apply (log_le_log_iff (div_pos (long_K_pos _ _ _) (momentZoneG_pos _ _))
    (div_pos (long_K_pos _ _ _) (momentZoneG_pos _ _))).mp
  rw [he,he]
  have hi : IntegrableOn f (Ioi a) :=
    (momentZone_log_tail p v z a).1.sub (momentZoneRate_int hr a)
  exact neg_le_neg (setIntegral_mono_set hi (ae_of_all _ hf)
    (ae_of_all _ (fun _ h => Ioi_subset_Ioi hab h)))

end Selection
