import EdgeSmooth
import EdgeSmoothMass

/-! A sharper pair of constants for a smaller score at the middle level. -/
noncomputable section
open Real Set
namespace Selection

theorem edge_smooth_tight {n : ℕ} {u c : Fin n → ℝ} {x b : ℝ}
    (hu : Law u) (hb : 0 < b) (hJ : gaussianJ u c (-x) = b)
    (hS : gaussianM u c x ≤ 2.5) (hb' : 1 ≤ 160*b) :
    ∀ t ∈ Icc 0 x, deriv (deriv (gaussianM u c)) t ≤ 59 := by
  intro t ht
  have hlt : b ≤ gaussianJ u c (-t) :=
    hJ.symm.trans_le ((gaussianJ_strictMono hu c).monotone (neg_le_neg ht.2))
  have h3 : deriv (deriv (deriv (gaussianJ u c))) (-t) / gaussianJ u c (-t) ≤ 48 := by
    rw [div_le_iff₀ (hb.trans_le hlt)]
    have hU := (gaussianJ_third_cuts hu c (-t)).trans_le (short_third_cap_le u c (-t))
    linarith only [hU,hlt,hb']
  have hm := gaussianM_pos hu c t
  have hM := ((gaussianM_increasing hu c).monotone ht.2).trans hS
  have hc := mul_lt_mul_of_pos_left (gaussianM_deriv_lt_one hu c t) hm
  rw [gaussianM_second_formula hu]
  linarith only [h3,hM,hc,pow_pos hm 3]


theorem edge_smooth_mass_tight {n : ℕ} {u c : Fin n → ℝ} {i j : Fin n} {x b p q : ℝ}
    (hu : Law u) (hi : i ∈ positiveSupport u)
    (hj : j ∈ positiveSupport u) (hne : i ≠ j) (hb : 0 < b)
    (hp : p < 0.3) (hq : 0 < q)
    (hm : ∀ k ∈ middleLabels (positiveSupport u) i j, c k = -x)
    (h1 : u i = b*exp p) (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q)) (hS : gaussianM u c x ≤ 2.5) : 1 ≤ 160*b := by
  refine edge_smooth_mass_aux hu hi hj hne hb hp hq hm h1 h2 h3 hS ?_
  have hs : √(2*π) ≤ (2.51:ℝ) := sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_d20]⟩
  have h := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 2.72) 3
  rw [← exp_nat_mul] at h
  have h1' : exp (0.125:ℝ) ≤ 8/7 := by
    have h' := add_one_le_exp (-(0.125:ℝ))
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at h'
    linarith only [h']
  have he : exp ((2.5:ℝ)^2/2) ≤ 24 := by
    rw [show (2.5:ℝ)^2/2 = (3:ℕ)*(1:ℝ)+0.125 by norm_num,exp_add]
    exact (mul_le_mul h h1' (exp_pos _).le (by norm_num)).trans (by norm_num)
  have hm' := mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2.5))
    he (exp_pos _).le (by norm_num)
  linarith only [hm']

end Selection
