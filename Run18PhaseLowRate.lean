import Rank8Rate
import Orbit11Ray

/-! A uniform log-score separation for any active label. The law and offsets do not have to solve the stationarity equations. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}

theorem phaselow18_rate {p z : Fin n → ℝ} {i : Fin n}
    (hp : Law p) (hi : 0 < p i) (hx : x < z i) :
    rankMean 1 * (z i-x) ≤ log (gaussianJ p z (z i) / gaussianJ p z x) := by
  have ht : rankMean 1 ≤ gaussianM p z (-z i) := by
    have hr := rank_score hp (v:=z) (a:=z i)
      (Finset.singleton_subset_iff.mpr (mem_positiveSupport.mpr hi)) (by simp) (by simp)
    simpa using hr
  let f := logGap (gaussianJ p z)
  have hg : f (-x)-f (-z i) = log (gaussianJ p z (z i) / gaussianJ p z x) := by
    have hj := fun t => (gaussianJ_pos hp z t).ne'
    simp only [f,logGap,neg_neg,Real.log_div (hj _) (hj _)]
    ring
  have hf (t : ℝ) : HasDerivAt f (gaussianM p z t) t := gaussianLogGap_deriv hp z t
  obtain ⟨t,ht',he⟩ := exists_hasDerivAt_eq_slope f (gaussianM p z) (neg_lt_neg hx)
    (continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)).continuousOn
    (fun t _ => hf t)
  have hc := ht.trans ((gaussianM_increasing hp z).monotone ht'.1.le)
  rw [he,show -x - -z i = z i-x by ring,le_div_iff₀ (sub_pos.mpr hx),hg] at hc
  exact hc

end Selection
