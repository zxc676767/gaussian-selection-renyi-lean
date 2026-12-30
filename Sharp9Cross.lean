import Sharp9Origin

/-! For an arbitrary list, division by a translated power with the same
number of factors gives a ratio with interval sublevel sets. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


theorem sharp9_aggregate (p v : Fin n → ℝ) :
    Monotone (fun u => (gaussianReverseSum p v u / gaussianOmega u -
      ((positiveSupport p).card:ℝ))/millsL u) := by
  have he (u : ℝ) : (gaussianReverseSum p v u / gaussianOmega u -
      ((positiveSupport p).card:ℝ))/millsL u =
      ∑ i ∈ positiveSupport p, (shiftedHazard (v i) u-1)/millsL u := by
    simp only [gaussianReverseSum,shiftedHazard,← Finset.sum_div,
      Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
  intro a b hab
  dsimp only
  rw [he a,he b]
  exact Finset.sum_le_sum fun i _ => sharp9_slope (v i) hab

theorem sharp9_cross (hr : k = (positiveSupport p).card)
    {J I : ℝ} (hJ : 0 < J) (hI : 0 < I) {a b c : ℝ}
    (hab : a < b) (hbc : b < c)
    (ha : gaussianK p v a / J < tiltR k a / I)
    (hc : gaussianK p v c / J < tiltR k c / I) :
    gaussianK p v b / J < tiltR k b / I := by
  subst k
  let r : ℝ := (positiveSupport p).card
  let F := fun t => log (tiltR r t / I) - log (gaussianK p v t / J)
  let D := fun t => r*gaussianOmega t - gaussianReverseSum p v t
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    have hk := long_K_pos p v t
    have ht := tiltR_pos r t
    convert (((tiltR_deriv r t).div_const I).log (div_pos ht hI).ne').sub
      (((fisher_K_deriv p v t).div_const J).log (div_pos hk hJ).ne') using 1
    unfold D
    field_simp
  have hs (t : ℝ) : 0 < F t ↔ gaussianK p v t / J < tiltR r t / I :=
    sub_pos.trans (log_lt_log_iff (div_pos (long_K_pos _ _ _) hJ) (div_pos (tiltR_pos _ _) hI))
  apply (hs b).mp
  by_contra! hh
  obtain ⟨s,h₁,he⟩ := exists_hasDerivAt_eq_slope F D hab
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  obtain ⟨u,h₂,hf⟩ := exists_hasDerivAt_eq_slope F D hbc
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hds : D s < 0 := he.trans_lt (div_neg_of_neg_of_pos
    (sub_neg.mpr (hh.trans_lt ((hs a).mpr ha))) (sub_pos.mpr hab))
  have hdu : 0 < D u := hf.symm.trans_gt (div_pos
    (sub_pos.mpr (hh.trans_lt ((hs c).mpr hc))) (sub_pos.mpr hbc))
  exact (not_lt_of_ge (sharp9_aggregate p v (h₁.2.trans h₂.1).le))
    ((div_neg_of_neg_of_pos (sub_neg.mpr ((div_lt_iff₀ (gaussianOmega_pos _)).mpr
      (sub_pos.mp hdu))) (millsL_pos _)).trans
      (div_pos (sub_pos.mpr ((lt_div_iff₀ (gaussianOmega_pos _)).mpr (sub_neg.mp hds))) (millsL_pos _)))

end Selection
