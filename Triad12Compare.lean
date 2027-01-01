import Triad12Ray
import ThresholdLift

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open SharpGap MeasureTheory ProbabilityTheory

def triad12Weighted (a b c t : ℝ) := pairKernel a b t * gaussianPhi (t-c)

theorem triad12_weight_int (a b c : ℝ) : Integrable (triad12Weighted a b c) := by
  exact tri8_phi_mul (pairKernel_integrable a b) (-c)

theorem triad12_mass (a b c : ℝ) :
    (∫ t, triad12Weighted a b c t) = tri8Mass (a-b) (a-c) := by
  rw [← integral_add_right_eq_self (triad12Weighted a b c) a,tri8Mass]
  apply integral_congr_ae
  filter_upwards with t
  rw [triad12Weighted,pairKernel,add_sub_cancel_right,add_sub_assoc,add_sub_assoc]

theorem triad12_weight_inc {b c : ℝ} (hc : c ≤ b) :
    Monotone (fun t => gaussianPhi (t-b)/gaussianPhi (t-c)) := by
  have hd (d t : ℝ) : HasDerivAt (fun v => gaussianPhi (v-d))
      (gaussianPDFReal 0 1 (t-d)) t := by
    simpa only [Function.comp_def,mul_one] using
      (gaussianPhi_deriv (t-d)).comp t ((hasDerivAt_id' t).sub_const d)
  have hh (t) := (hd b t).div (hd c t) (gaussianPhi_pos _).ne'
  refine monotone_of_deriv_nonneg (fun t => (hh t).differentiableAt) (fun t => ?_)
  rw [(hh t).deriv]
  apply div_nonneg _ (sq_nonneg _)
  apply sub_nonneg.mpr
  have h := gaussianOmega_strictAnti.antitone (sub_le_sub_left hc t)
  rw [gaussianOmega,gaussianOmega,div_le_div_iff₀ (gaussianPhi_pos _) (gaussianPhi_pos _)] at h
  exact le_trans (le_of_eq (mul_comm _ _)) h

theorem triad12_odds {a b c : ℝ} (hb : b < a) (hc : c ≤ b) :
    tri8Mass (a-b) (a-c) / tri8Mass (b-a) (b-c) ≤
      tri8Mass (a-b) (a-b) / tri8Mass (-(a-b)) 0 := by
  let w := fun t => gaussianPhi (t-b)/gaussianPhi (t-c)
  have h (a' b' : ℝ) : (fun t => triad12Weighted a' b' c t*w t) = triad12Weighted a' b' b := by
    funext t
    unfold triad12Weighted w
    field_simp [(gaussianPhi_pos (t-c)).ne']
    ring
  have hi (a' b' : ℝ) : Integrable (fun t => triad12Weighted a' b' c t*w t) := by
    rw [h]
    exact triad12_weight_int a' b' b
  have hr (x y : ℝ) (hxy : x < y) :
      triad12Weighted a b c x * triad12Weighted b a c y ≤
      triad12Weighted b a c x * triad12Weighted a b c y := by
    unfold triad12Weighted
    linarith only [mul_le_mul_of_nonneg_right (pairKernel_ratio hb hxy)
      (mul_pos (gaussianPhi_pos (x-c)) (gaussianPhi_pos (y-c))).le]
  have hw := weight_favoured (triad12_weight_int a b c) (triad12_weight_int b a c)
    (hi a b) (hi b a) hr (triad12_weight_inc hc)
  rw [h,h,triad12_mass,triad12_mass,triad12_mass,triad12_mass,sub_self] at hw
  rw [div_le_div_iff₀ (tri8_mass_pos _ _) (tri8_mass_pos _ _),neg_sub,mul_comm (tri8Mass (a-b) (a-b))]
  exact hw

variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

theorem PriceSolution.triad12_odds_le (hs : PriceSolution α h u c) (ha : 1 < α)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i) (htop : c i = 0)
    (hn : (positiveSupport u).card = 3) (hp : log (u i/u k) < 2) :
    log (u i/u k) ≤ 1.275*(-c k) := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have h1 := hs.ordered ha hk hki
  have h2 := hs.ordered ha hj hjk
  have hik : i ≠ k := fun e => h1.ne (congrArg c e.symm)
  have hkj : k ≠ j := fun e => h2.ne (congrArg c e.symm)
  have hij : i ≠ j := fun e => (h2.trans h1).ne (congrArg c e.symm)
  have he : c i-c k = -c k := by rw [htop,zero_sub]
  rw [← he]
  by_cases h : c i-c k ≤ 1.57
  · apply (log_le_iff_le_exp (div_pos hi hk)).mpr
    rw [hs.mass i hi,hs.mass k hk,tri8_mass hn hi hk hj hik hij hkj,
      tri8_mass hn hk hi hj hik.symm hkj hij]
    apply le_trans (triad12_odds h1 h2.le)
    rw [div_le_iff₀ (tri8_mass_pos _ _)]
    exact triad12_ray_exp (sub_pos.mpr h1) h
  linarith only [h,hp]

end Selection
