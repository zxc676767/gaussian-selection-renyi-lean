import TriadDomination
import ThresholdSecant
import NonregularPrefix

noncomputable section
open Real Set SharpGap
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {x : ℝ}

theorem cone_lower (hu : Law u) {i k : Fin n} (hi : 0 < u i) (hk : 0 < u k)
    (hc : c i = 0) (hk' : c k = -x) (hx : 0 < x) (hx' : x ≤ 0.1) :
    0.39*x ≤ logGap (gaussianJ u c) x := by
  have h := common_score_lower hu hi hk (show c k < c i by linarith)
  rw [hc,hk',zero_sub,neg_neg,gaussianOddsRate,if_neg hx.ne'] at h
  have hh := (gaussian_odds_cubic hx.le (by linarith)).trans
    ((div_le_div_iff_of_pos_right hx).mp h)
  apply le_trans _ hh
  have hs : √π ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_d4]⟩
  have h₁ : 1 ≤ 2 / √π := (le_div_iff₀ (by positivity : 0 < √π)).mpr (by linarith)
  unfold cubic
  have hl := mul_le_mul_of_nonneg_left h₁ hx.le
  linarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 1+11*x^2/600 by nlinarith)
    (show 0 ≤ x*(2/√π) by positivity)]

theorem cone_first (hu : Law u) (c : Fin n → ℝ) (hx : 0 < x) :
    gaussianM u c x*x ≤ logGap (gaussianJ u c) x + x^2/2 ∧
      logGap (gaussianJ u c) x ≤ gaussianM u c x*x := by
  let M := gaussianM u c
  let K := logGap (gaussianJ u c)
  have hzero : K 0 = 0 := by
    simp [K,logGap,div_self (gaussianJ_pos hu c 0).ne']
  have hd (t : ℝ) : HasDerivAt (fun z => K z-z^2/2) (M t-t) t := by
    convert (gaussianLogGap_deriv hu c t).sub (((hasDerivAt_id' t).pow 2).div_const 2) using 1
    norm_num [M]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ hx
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  rw [hzero] at he
  norm_num at he
  have hh : M x-x ≤ M t-t := (gaussianM_difference hu c).antitone ht.2.le
  rw [he,le_div_iff₀ hx] at hh
  obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_slope K M hx
    (fun t _ => (gaussianLogGap_deriv hu c t).continuousAt.continuousWithinAt)
    (fun t _ => gaussianLogGap_deriv hu c t)
  have hk : M s ≤ M x := (gaussianM_increasing hu c).monotone hs.2.le
  rw [hs',hzero,sub_zero,sub_zero,div_le_iff₀ hx] at hk
  change M x*x ≤ K x + x^2/2 ∧ K x ≤ M x*x
  exact ⟨by linarith only [hh],hk⟩

end Selection
