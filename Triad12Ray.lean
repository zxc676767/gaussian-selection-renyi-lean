import Triad12Taylor
import Tri8Point

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open ProbabilityTheory MeasureTheory
variable {x : ℝ}

theorem triad12_phi {t : ℝ} (ht : 0 ≤ t) :
    gaussianPhi (t/√6) ≤ 0.5+0.163*t := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,zero_div,long_phi_zero]
    norm_num
  have hp : 0 < t/√6 := by positivity
  obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_slope gaussianPhi (gaussianPDFReal 0 1) hp
    (fun s _ => (gaussianPhi_deriv s).continuousAt.continuousWithinAt)
    (fun s _ => gaussianPhi_deriv s)
  have hh : scoreNormalConst ≤ 0.3991 := by
    unfold scoreNormalConst
    rw [div_le_iff₀ (by positivity)]
    have hu : (2.506:ℝ) < √(2*π) := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_d4])
    linarith only [hu]
  have hl := (scoreNormal_le z).trans hh
  rw [hz,long_phi_zero,sub_zero,div_le_iff₀ hp] at hl
  have h6 : (2.449:ℝ) < √6 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have ht' : 0.3991*(t/√6) ≤ 0.163*t := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right h6 h,h]
  linarith only [hl,ht']

theorem triad12_edge {t : ℝ} (ht : 0 ≤ t) :
    2*tri8Weight t t ≤ 0.5643*(0.5+0.163*t)*triad12Bell (t^2/4) := by
  have hb := triad12_bell (show 0 ≤ t^2/4 by positivity)
  have hc : 1/√π ≤ 0.5643 := by
    rw [div_le_iff₀ (by positivity)]
    have hu : (1.7724:ℝ) < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_d4])
    linarith only [hu]
  have hf := mul_le_mul hc (triad12_phi ht) (gaussianPhi_pos _).le (by norm_num)
  have h := mul_le_mul hf hb (exp_pos _).le (by positivity)
  unfold tri8Weight
  rw [show 2*t-t = t by ring,neg_div]
  exact le_trans (le_of_eq (by ring)) h

theorem triad12_ray_top (t : ℝ) :
    HasDerivAt (fun s => tri8Mass s s) (2*tri8Weight t t) t := by
  simpa only [one_mul,two_mul] using tri8_ray_deriv 1 1 t

theorem triad12_ray_sum (x : ℝ) : tri8Mass x x+2*tri8Mass (-x) 0 = 1 := by
  let f := fun s => tri8Mass s s+2*tri8Mass (-s) 0
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have hq : HasDerivAt (fun s => tri8Mass (-s) 0) (-tri8Weight (-t) 0) t := by
      simpa only [zero_mul,neg_one_mul,add_zero] using tri8_ray_deriv (-1) 0 t
    convert (triad12_ray_top t).add (hq.const_mul 2) using 1
    unfold tri8Weight
    rw [show 2*t-t=t by ring,show 2*(0:ℝ)-(-t)=t by ring,neg_sq]
    ring
  have h := is_const_of_deriv_eq_zero (f := f) (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) x 0
  have h0 : tri8Mass 0 0 = 1/3 := by
    simpa only [tri8Mass,add_zero,sq,mul_assoc] using triad_integral_pdf_Phi_sq
  change f x = 1
  rw [h]
  unfold f
  norm_num [h0]

theorem triad12_ray_le (hx : 0 < x) : tri8Mass x x ≤ triad12Upper x := by
  have h0 : tri8Mass 0 0 = 1/3 := by
    simpa only [tri8Mass,add_zero,sq,mul_assoc] using triad_integral_pdf_Phi_sq
  let f := fun t => triad12Upper t-tri8Mass t t
  let g := fun t => 0.5643*(0.5+0.163*t)*triad12Bell (t^2/4)-2*tri8Weight t t
  have hd (t) : HasDerivAt f (g t) t := (triad12_upper_deriv t).sub (triad12_ray_top t)
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope f g hx
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  have h : 0 ≤ g v := sub_nonneg.mpr (triad12_edge hv.1.le)
  rw [he,sub_zero,le_div_iff₀ hx,zero_mul] at h
  have hh : f 0 = 0 := by norm_num [f,triad12Upper,h0]
  rw [hh,sub_zero] at h
  exact sub_nonneg.mp h

theorem triad12_ray_exp (hx : 0 < x) (hu : x ≤ 1.57) :
    tri8Mass x x ≤ exp (1.275*x) * tri8Mass (-x) 0 := by
  have h := triad12_upper_sign hx.le hu
  have he := triad12_e_lower (show 0 ≤ 1.275*x by positivity)
  have hq := triad12_ray_sum x
  have hp := triad12_ray_le hx
  have ha : 1-triad12Upper x ≤ 2*tri8Mass (-x) 0 := by linarith only [hq,hp]
  have hE : 0 ≤ triad12E (1.275*x) := by unfold triad12E; positivity
  have hQ : 0 ≤ 2*tri8Mass (-x) 0 := by
    exact mul_nonneg (by norm_num) (tri8_mass_pos _ _).le
  linarith only [hp,h,mul_le_mul ha he hE hQ]

end Selection
