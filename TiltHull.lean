import TiltTrial
import TiltEnvelope
import TiltMonotone
import TiltLimit

/-! A rescaling and a two-sided tangent bound give convergence
of the four-factor infimum without any minimizing selector. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem tilt_pair_reparam (v r : ℝ) : tiltPair v (r/millsL v) = tiltSample v r := by
  unfold tiltPair tiltSample tiltStep
  rw [neg_div,← sub_eq_add_neg,← mul_div_assoc]
  ring

theorem tilt_sample_le (v r : ℝ) (hr : 0 ≤ r) : tiltEnv v ≤ tiltSample v r := by
  rw [← tilt_pair_reparam]
  exact tiltEnv_le v (div_nonneg hr (millsL_pos v).le)

theorem tilt_lower {v a : ℝ} (h : ∀ r : ℝ, 0 ≤ r → a ≤ tiltSample v r) : a ≤ tiltEnv v := by
  apply le_tiltEnv
  intro b hb
  have hs := h (b*millsL v) (mul_nonneg hb (millsL_pos _).le)
  rwa [← tilt_pair_reparam,mul_div_cancel_right₀ _ (millsL_pos _).ne'] at hs

theorem tiltEnv_mono : Monotone tiltEnv := by
  intro u v huv
  apply tilt_lower
  intro r hr
  refine (tilt_sample_le u r hr).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (tilt_ratio_mono (-r) huv) (by norm_num))
    (mul_le_mul_of_nonneg_left (tilt_ratio_mono (2*r) huv) (by norm_num))

theorem tilt_speed_limit (s : ℝ) :
    Tendsto (fun v => tiltSpeed v s) atTop (𝓝 (exp (-s))) := by
  simpa only [one_mul] using (tilt_length_limit s).mul (tilt_ratio_limit s)

theorem tiltEnv_top : Tendsto tiltEnv atTop (𝓝 (3 * 2 ^ (1/3:ℝ))) := by
  let s := log 2/3
  have hs : s ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold s; linarith [log_two_gt_d9],by unfold s; linarith [log_two_lt_d9]⟩
  obtain ⟨ha,hb,hc⟩ := tilt_cube
  change 2 * exp (-(2*s)) = exp s at hb
  change exp s = 2 ^ (1/3:ℝ) at ha
  change 3 * exp s ≤ 2*exp 1 at hc
  have hu : Tendsto (fun v => tiltSample v s) atTop (𝓝 (3 * exp s)) := by
    have ht := ((tilt_ratio_limit (-s)).const_mul 2).add ((tilt_ratio_limit (2*s)).const_mul 2)
    rw [neg_neg,hb,show 2*exp s+exp s = 3*exp s by ring] at ht
    exact ht
  have hd : Tendsto (fun v => tiltSlope v s) atTop (𝓝 0) := by
    have ht := ((tilt_speed_limit (-s)).const_mul 2).sub ((tilt_speed_limit (2*s)).const_mul 4)
    rw [neg_neg,show 2*exp s-4*exp (-(2*s))=0 by linarith only [hb]] at ht
    exact ht
  have hl := ((tilt_ratio_limit (-1)).const_mul 2).min (hu.sub hd.abs)
  rw [neg_neg,abs_zero,sub_zero,min_eq_right hc] at hl
  rw [← ha]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun v => tilt_lower fun _ hr => tilt_sample_lower hs hr v) (fun v => tilt_sample_le v s hs.1)

theorem lemma195 : Monotone tiltEnv ∧ Tendsto tiltEnv atBot (𝓝 3) ∧
    Tendsto tiltEnv atTop (𝓝 (3 * 2 ^ (1/3:ℝ))) :=
  ⟨tiltEnv_mono,tiltEnv_bot,tiltEnv_top⟩

end Selection
