import Rank8Scalar
import Rank8Mean
import Rank8Split
import TriadLarge

noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h a T η : ℝ} {i j k : Fin n}

theorem PriceSolution.rank_rate (hs : PriceSolution α h p v) (hi : 0 < p i)
    (hab : a ≤ v i) :
    (v i-a)/4 ≤ secRate (gaussianJ p v) (v i) a ∧
    rankMean 1 ≤ secRate (gaussianJ p v) (v i) a := by
  have ht : rankMean 1 ≤ gaussianM p v (-v i) := by
    have hr := rank_score hs.law (v := v) (a := v i)
      (singleton_subset_iff.mpr (mem_positiveSupport.mpr hi))
      (by simp) (by simp)
    simpa using hr
  rcases hab.eq_or_lt with h|h
  · subst a
    simp only [gaussianM,neg_neg] at ht
    simpa [secRate] using And.intro ((rankMean_pos (show 0 < 1 by decide)).le.trans ht) ht
  rw [secRate,if_neg h.ne,le_div_iff₀ (sub_pos.mpr h),le_div_iff₀ (sub_pos.mpr h)]
  let k := logGap (gaussianJ p v)
  obtain ⟨_,_,_,hp⟩ := hs.price
  have hg : k (-a)-k (-v i) = log (gaussianJ p v (v i) / gaussianJ p v a) := by
    have hj := fun t => (gaussianJ_pos hs.law v t).ne'
    simp only [k,logGap,neg_neg,Real.log_div (hj _) (hj _)]
    ring
  rw [← hg]
  constructor
  · have hd (t : ℝ) : HasDerivAt (fun z => k z-z^2/4) (gaussianM p v t-t/2) t := by
      convert (gaussianLogGap_deriv hs.law v t).sub (((hasDerivAt_id' t).pow 2).div_const 4) using 1
      norm_num
      ring
    have hm := monotone_of_deriv_nonneg (f := fun z => k z-z^2/4)
      (fun t => (hd t).differentiableAt) (fun t => by
        rw [(hd t).deriv];exact sub_nonneg.mpr (hs.half_gap t))
    have hu : k (-v i)-(-v i)^2/4 ≤ k (-a)-(-a)^2/4 := hm (neg_le_neg h.le)
    linarith only [hu,mul_nonneg (neg_nonneg.mpr (hp i hi).1) (sub_nonneg.mpr h.le)]
  have hf (t : ℝ) : HasDerivAt k (gaussianM p v t) t := gaussianLogGap_deriv hs.law v t
  obtain ⟨t,ht',he⟩ := exists_hasDerivAt_eq_slope k (gaussianM p v) (neg_lt_neg h)
    (continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)).continuousOn
    (fun t _ => hf t)
  have hc := ht.trans ((gaussianM_increasing hs.law v).monotone ht'.1.le)
  rw [he, show -a - -v i = v i-a by ring, le_div_iff₀ (sub_pos.mpr h)] at hc
  exact hc

end Selection
