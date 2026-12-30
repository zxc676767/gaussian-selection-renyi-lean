import NearAnchor
import TiltOffsets
import CompactFinish
import LastMean

/-! Comparison with the density of the maximum of j normals. -/
noncomputable section
open Real MeasureTheory Set Finset
namespace Selection
variable {n j : ℕ} {p v : Fin n → ℝ} {α β h a : ℝ}

def rankMean (k : ℕ) := gaussianM (nearUniform k) 0 0

theorem rankMean_pos (hj : 0 < j) : 0 < rankMean j :=
  gaussianM_pos (nearUniform_law hj) _ _

theorem rank_ratio_mono {s : Finset (Fin n)} (hs : s ⊆ positiveSupport p)
    (hv : ∀ i ∈ s, a ≤ v i) (hj : 0 < s.card) :
    Monotone (fun t => gaussianK p v (a+t) / gaussianK (nearUniform s.card) 0 t) := by
  let r := nearUniform s.card
  let f := fun t => log (gaussianK p v (a+t)) - log (gaussianK r 0 t)
  have hd (t) : HasDerivAt f
      (gaussianReverseSum p v (a+t) - gaussianReverseSum r 0 t) t := by
    simpa only [f,zero_add] using (tilt_shift_log p v a t).sub (tilt_shift_log r 0 0 t)
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv,sub_nonneg]
    have he : positiveSupport r = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun i => mem_positiveSupport.mpr (nearUniform_pos hj i)
    unfold gaussianReverseSum
    rw [he]
    simp only [Pi.zero_apply,sub_zero,sum_const,card_univ,Fintype.card_fin]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun i _ _ => (gaussianOmega_pos _).le))
    rw [← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => gaussianOmega_strictAnti.antitone (by linarith [hv i hi])
  intro x y hxy
  have h := hm hxy
  unfold f at h
  rw [← log_div (long_K_pos _ _ _).ne' (long_K_pos _ _ _).ne',
    ← log_div (long_K_pos _ _ _).ne' (long_K_pos _ _ _).ne'] at h
  exact (log_le_log_iff (div_pos (long_K_pos _ _ _) (long_K_pos _ _ _))
    (div_pos (long_K_pos _ _ _) (long_K_pos _ _ _))).mp h

theorem rank_score (hp : Law p) {s : Finset (Fin n)} (hs : s ⊆ positiveSupport p)
    (hv : ∀ i ∈ s, a ≤ v i) (hj : 0 < s.card) :
    rankMean s.card ≤ gaussianM p v (-a) := by
  let r := nearUniform s.card
  let m := rankMean s.card
  have hr := nearUniform_law hj
  let R := fun t => gaussianK p v (a+t) / gaussianK r 0 t
  let c := gaussianJ r 0 0 / gaussianJ p v a
  have hc : 0 < c := div_pos (gaussianJ_pos hr _ _) (gaussianJ_pos hp _ _)
  have hm : Monotone R := rank_ratio_mono hs hv hj
  let b := R (millsX m)*c
  have hid (t : ℝ) : R t * c * nearDensity r 0 0 t = nearDensity p v (-a) t := by
    unfold R c nearDensity
    rw [sub_zero,neg_zero,neg_neg,sub_neg_eq_add,add_comm t a]
    field_simp [(long_K_pos r 0 t).ne',(gaussianJ_pos hr 0 0).ne',(gaussianJ_pos hp v a).ne']
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (long_K_pos r 0 t).ne'
      (gaussianJ_pos hp v a).ne') (gaussianJ_pos hr 0 0).ne')]
    ring
  have hpt (t : ℝ) :
      b*(nearDensity r 0 0 t * millsL t - m*nearDensity r 0 0 t) ≤
        nearDensity p v (-a) t * millsL t - m*nearDensity p v (-a) t := by
    have h₀ : 0 ≤ (R t - R (millsX m))*(millsL t - m) := by
      have hmx := millsL_x (show 0 < m from rankMean_pos hj)
      rcases le_total (millsX m) t with h|h
      · exact mul_nonneg (sub_nonneg.mpr (hm h))
          (sub_nonneg.mpr (hmx.symm.trans_le (millsL_strict.monotone h)))
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm h))
        (sub_nonpos.mpr ((millsL_strict.monotone h).trans_eq hmx))
    have hh : 0 < nearDensity r 0 0 t :=
      div_pos (mul_pos (long_K_pos _ _ _) (gaussianOmega_pos _)) (gaussianJ_pos hr _ _)
    rw [← hid]
    unfold b
    linarith only [mul_nonneg h₀ (mul_pos hc hh).le]
  obtain ⟨h1,e1⟩ := near_first hp v (-a)
  obtain ⟨h2,e2⟩ := near_mass hp v (-a)
  obtain ⟨h3,e3⟩ := near_first hr 0 0
  obtain ⟨h4,e4⟩ := near_mass hr 0 0
  have h := integral_mono ((h3.sub (h4.const_mul m)).const_mul b) (h1.sub (h2.const_mul m)) hpt
  rw [integral_mul_left] at h
  simp only [Pi.sub_apply] at h
  rw [integral_sub h3 (h4.const_mul m),integral_sub h1 (h2.const_mul m),
    integral_mul_left,integral_mul_left,e1,e2,e3,e4] at h
  change b*(m-m*1) ≤ gaussianM p v (-a)-m*1 at h
  change m ≤ _
  linarith

end Selection
