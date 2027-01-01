import Triad12Logistic
import Triad12Taylor

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {x y p : ℝ}
set_option maxHeartbeats 1200000

theorem triad12_reverse (hu : Law u) (hx : 0 < x) (hy : 0 < y)
    (hp : logGap (gaussianJ u c) x = p)
    (hw : ∀ s ∈ Icc 0 (x+y), 0.27*gaussianM u c s-0.04*(gaussianM u c s)^2 ≤
      deriv (gaussianM u c) s) :
    0.27*(1-exp (-(0.04*p))) ≤ 0.04*gaussianM u c x*(1-exp (-(0.27*x))) := by
  let M := gaussianM u c
  let K := logGap (gaussianJ u c)
  let F := fun t => 0.27*exp (0.04*(K t-K x))-0.04*M x*exp (0.27*(t-x))
  let D := fun t => 0.27*0.04*
      (M t*exp (0.04*(K t-K x))-M x*exp (0.27*(t-x)))
  have hd (t) : HasDerivAt F (D t) t := by
    have h1 := (((gaussianLogGap_deriv hu c t).sub_const (K x)).const_mul 0.04).exp
    have h2 := (((hasDerivAt_id' t).sub_const x).const_mul 0.27).exp
    convert (h1.const_mul 0.27).sub (h2.const_mul (0.04*M x)) using 1
    unfold D M K
    ring
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F D hx
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hw' : ∀ t ∈ Icc 0 (s+(x+y-s)), 0.27*M t-0.04*(M t)^2 ≤ deriv M t := by
    rw [show s+(x+y-s) = x+y by ring]
    exact hw
  have ht := triad12_tilt hu hs.1 hw' x
    (show x ∈ Ioo s (s+(x+y-s)) from ⟨hs.2,by linarith only [hy]⟩)
  have hD : D s ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    apply sub_nonpos.mpr
    change M s*exp (0.04*(K s-K x)) ≤ M x*exp (0.27*(s-x))
    rw [show 0.04*(K s-K x) = -(0.04*(K x-K s)) by ring,
      show 0.27*(s-x) = -(0.27*(x-s)) by ring,exp_neg,exp_neg,
      ← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (exp_pos _)]
    exact ht
  rw [he,sub_zero,div_le_iff₀ hx,zero_mul] at hD
  have h0 : K 0 = 0 := logGap_zero _ (gaussianJ_pos hu c 0)
  have hp' : K x = p := hp
  unfold F at hD
  rw [h0,hp',sub_self,sub_self,mul_zero,mul_zero,exp_zero,zero_sub,zero_sub,
    mul_neg,mul_neg] at hD
  unfold M at hD
  linarith only [hD]

theorem triad12_negative_cubic {t : ℝ} (ht : 0 ≤ t) :
    1-exp (-t) ≤ t*(1-t/2+t^2/6) := by
  let g := fun z : ℝ => (1-z+z^2/2-z^3/6)*exp z
  have hd (z : ℝ) : HasDerivAt g (-(z^3)/6*exp z) z := by
    have h := hasDerivAt_id' z
    convert ((((h.const_sub 1).add ((h.pow 2).div_const 2)).sub
      ((h.pow 3).div_const 6)).mul (hasDerivAt_exp z)) using 1
    ring
  have hg : g t ≤ 1 := by
    rcases ht.eq_or_lt with e|h
    · rw [← e]; norm_num [g]
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope g
      (fun z => -(z^3)/6*exp z) h (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => hd s)
    have hn : -(z^3)/6*exp z ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (pow_nonneg hz.1.le 3)) (by norm_num)) (exp_pos _).le
    rw [he,sub_zero,div_le_iff₀ h,zero_mul,sub_nonpos] at hn
    exact hn.trans_eq (by norm_num [g])
  rw [exp_neg,← one_div,sub_le_comm,le_div_iff₀ (exp_pos _)]
  unfold g at hg
  linarith only [hg]

def triad12U (p : ℝ) := 1-(18/85*p)/2+(18/85*p)^2/6

theorem triad12_reverse_scalar (hx : 0 < x) (hv : x < 16/9)
    (hp : 0 < p) (hp' : p < 2) (hP : p ≤ 1.275*x)
    {S : ℝ} (hS : 0 < S)
    (hc : 0.27*(1-exp (-(0.04*p))) ≤ 0.04*S*(1-exp (-(0.27*x)))) :
    p*(1-0.02*p) ≤ S*x*triad12U p := by
  have hh : 0.04*p*(1-0.02*p) ≤ 1-exp (-(0.04*p)) := by
    have he := triad12_bell (show 0 ≤ 0.04*p by positivity)
    unfold triad12Bell at he
    linarith only [he,mul_le_mul_of_nonneg_left hp'.le (pow_nonneg hp.le 3),pow_pos hp 3]
  have ht : 1-exp (-(0.27*x)) ≤ 0.27*x*triad12U p := by
    apply le_trans (triad12_negative_cubic (by positivity))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold triad12U
    linarith only [mul_nonneg
      (show 0 ≤ 0.27*x-18/85*p by linarith only [hP])
      (show 0 ≤ 3-0.27*x-18/85*p by linarith only [hp',hv])]
  linarith only [hh,hc,mul_le_mul_of_nonneg_left ht hS.le]

theorem triad12_gain (hx : 0 < x) (hp : 0 < p) (hp' : p < 2)
    {Λ S : ℝ} (hΛ : 0 < Λ) (hl : (1-0.0675*p)*x ≤ Λ*p)
    (hc : p*(1-0.02*p) ≤ S*x*triad12U p) : 1+0.007*p < Λ*S := by
  have hm : 0 < triad12U p := by
    unfold triad12U
    linarith only [hp',sq_nonneg (18/85*p)]
  have hf : (1+0.007*p)*triad12U p < (1-0.0675*p)*(1-0.02*p) := by
    unfold triad12U
    linarith only [hp,mul_le_mul_of_nonneg_left hp'.le hp.le,
      mul_le_mul_of_nonneg_left hp'.le (sq_nonneg p)]
  apply lt_of_mul_lt_mul_right _ (mul_nonneg hx.le hm.le)
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ 1-0.02*p by linarith only [hp']),
    mul_le_mul_of_nonneg_left hc hΛ.le,mul_lt_mul_of_pos_left hf hx]

end Selection
