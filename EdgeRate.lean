import EdgeActual
import CompactSecant

/-! Uniform lower bounds for the first logarithmic gap on an active edge. -/
noncomputable section
open Real SharpGap
namespace Selection

theorem edge_rate {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ} {i k : Fin n} {x p : ℝ}
    (hs : PriceSolution α h u c) (hi : i ∈ positiveSupport u) (hk : k ∈ positiveSupport u)
    (hc0 : c i = 0) (hck : c k = -x) (hx : 0 < x)
    (hl : logGap (gaussianJ u c) x = p) :
    9/8*x ≤ p ∧ gaussianM u c 0*x ≤ p := by
  have hz := logGap_zero _ (gaussianJ_pos hs.law c 0)
  constructor
  · rcases le_total x (9/2) with h|h
    · have hki : c k < c i := by rw [hck,hc0];exact neg_neg_of_pos hx
      have hne : i ≠ k := fun e => hki.ne (congrArg c e.symm)
      have hr := actual_rate_lower hs.law (mem_positiveSupport.mp hi)
        (mem_positiveSupport.mp hk) hne hki.le
      rw [secRate,if_neg hki.ne,hc0,hck,sub_neg_eq_add,zero_add] at hr
      have ht := (compact_rate_base hx.le h).trans hr
      rw [← hl,logGap]
      exact (le_div_iff₀ hx).mp ht
    let K := logGap (gaussianJ u c)
    have hd (t : ℝ) : HasDerivAt (fun z => K z-z^2/4) (gaussianM u c t-t/2) t := by
      convert (gaussianLogGap_deriv hs.law c t).sub
        (((hasDerivAt_id' t).pow 2).div_const 4) using 1
      norm_num
      ring
    have hm := monotone_of_deriv_nonneg (f := fun z => K z-z^2/4)
      (fun t => (hd t).differentiableAt) (fun t => by
        rw [(hd t).deriv];exact sub_nonneg.mpr (hs.half_gap t))
    have hq : K 0-0^2/4 ≤ K x-x^2/4 := hm hx.le
    unfold K at hq
    linarith only [hq,hz,hl,mul_le_mul_of_nonneg_right h hx.le]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (logGap (gaussianJ u c)) (gaussianM u c)
    hx (fun t _ => (gaussianLogGap_deriv hs.law c t).continuousAt.continuousWithinAt)
    (fun t _ => gaussianLogGap_deriv hs.law c t)
  rw [hl,hz,sub_zero,sub_zero] at he
  exact (le_div_iff₀ hx).mp (((gaussianM_increasing hs.law c) ht.1).le.trans_eq he)

end Selection
