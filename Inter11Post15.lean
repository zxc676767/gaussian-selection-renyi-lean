import Inter11Force15
import Inter11Strength

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h x a : ℝ}

theorem PriceSolution.inter11_terminal (hs : PriceSolution α h p v)
    (ha : 0 < a) (hx : a < x) (hm : 1.71 ≤ gaussianM p v x-0.18*(x-a)) :
    logGap (gaussianJ p v) x - logGap (gaussianJ p v) a ≤
      (x-a)*gaussianM p v x-0.09*(x-a)^2 := by
  let m := gaussianM p v x
  let F := fun t => logGap (gaussianJ p v) t - ((t-x)*m+0.09*(t-x)^2)
  let g := fun t => gaussianM p v t - (m+0.18*(t-x))
  have hd (t : ℝ) : HasDerivAt F (g t) t := by
    convert (gaussianLogGap_deriv hs.law v t).sub
      ((((hasDerivAt_id' t).sub_const x).mul_const m).add
        ((((hasDerivAt_id' t).sub_const x).pow 2).const_mul 0.09)) using 1
    unfold g
    norm_num
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F g hx
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hg : g t ≤ 0 := by
    by_contra! h
    unfold g m at h
    have ht0 := ha.trans ht.1
    obtain ⟨s,hs',hslope⟩ := exists_hasDerivAt_eq_slope (gaussianM p v)
      (deriv (gaussianM p v)) ht.2
      (fun t _ => ((gaussianM_smooth hs.law v).1 t).continuousAt.continuousWithinAt)
      (fun t _ => ((gaussianM_smooth hs.law v).1 t).hasDerivAt)
    have hm' : 1.71 ≤ gaussianM p v s := by
      linarith only [hm,h,ht.1,gaussianM_increasing hs.law v hs'.1]
    have h18 := hs.inter11_slope15 (ht0.trans hs'.1).le hm'
    rw [hslope,le_div_iff₀ (sub_pos.mpr ht.2)] at h18
    linarith only [h,h18]
  rw [he,div_le_iff₀ (sub_pos.mpr hx)] at hg
  unfold F m at hg
  linarith only [hg]

theorem PriceSolution.inter11_positive_arc (hs : PriceSolution α h p v)
    (hu : gaussianM p v 0 ≤ 1.28) (ht : 0 < x)
    (hc : ∀ s ∈ Icc 0 x, deriv (gaussianM p v) s < 1-1/3)
    (hm : 2 ≤ gaussianM p v x) (hx : x ≤ gaussianM p v x)
    (ha : 0.4 ≤ a) (ha' : a < 1) :
    logGap (gaussianJ p v) x ≤
      1.28*(a*x)+(a*x)^2/3+(x-a*x)*gaussianM p v x-0.09*(x-a*x)^2 := by
  have ha0 : 0 < a*x := mul_pos (by linarith only [ha]) ht
  have ha1 : a*x < x := by linarith only [mul_lt_mul_of_pos_right ha' ht]
  have hh := inter11_fisher_gap hs.law hu ha0 (fun t ht => hc t ⟨ht.1,ht.2.trans ha1.le⟩)
  have hm' : 1.71 ≤ gaussianM p v x-0.18*(x-a*x) := by
    linarith only [hm,hx,mul_le_mul_of_nonneg_right ha ht.le]
  linarith only [hh,hs.inter11_terminal ha0 ha1 hm']

end Selection
