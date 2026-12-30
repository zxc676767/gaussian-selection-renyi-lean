import Short9Amplify
import Short9Dual

/-! Three mass levels and a smaller residual window, with no dimension cap. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem short9_short_gap (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) {t : ℝ} (hx : 0 ≤ t)
    (hm : 15/4 ≤ gaussianM p v t) (hy : 5/4 ≤ gaussianM p v t-t) :
    gaussianM p v t * deriv (deriv (gaussianM p v)) t + 1/200 ≤
      2*(deriv (gaussianM p v) t)^2 := by
  rcases le_total (gaussianM p v t) 5 with hu|hu
  · exact short9_dual_four hp hv ht hx (by linarith only [hm]) hu (by linarith only [hy])
  linarith only [gap8_five hp hv ht hx hu hy]

theorem short9_amp_threshold : 1-log (normalLoss 3.75) ≤ 10.6 := by
  have he : log (3.75+1) ≤ 1.56 := by
    apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < 3.75+1)).mpr
    apply le_trans _ (SharpGap.pade_exp _)
    norm_num [SharpGap.num,SharpGap.den]
  apply (gap8_threshold_bound (show (0:ℝ) < 3.75 by norm_num)).trans
  exact (add_le_add le_rfl he).trans (by norm_num)

theorem PriceSolution.short9_amp_contact (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : α-1 ≤ 1/37 ∨ 3.75 ≤ gaussianM p v 0) (t : ℝ) (ht : 0 < t)
    (he : deriv (gaussianM p v) t = (α-1)*(gaussianM p v t)^2)
    (hlog : log (1+(α-1)*t*gaussianM p v t)/(α-1) ≤ logGap (gaussianJ p v) t) :
    gaussianM p v t * deriv (deriv (gaussianM p v)) t < 2*(deriv (gaussianM p v) t)^2 := by
  have hm : 3.75 ≤ gaussianM p v t := by
    rcases hr with hr|h0
    · exact (hs.short9_amp_force hr ht.le he.le).le
    exact h0.trans (gaussianM_increasing hs.law v ht).le
  have hp := gaussianM_pos hs.law v t
  obtain ⟨_,_,_,hv⟩ := hs.price
  rcases le_total (gaussianM p v t) 5 with hu|hmt
  · have hy : 1.25 ≤ gaussianM p v t-t := by
      rcases hr with hr|h0
      · by_contra! hh
        exact (short9_amp_long hs.law (fun i hi => (hv i hi).1) hs.top
          (sub_pos.mpr ha) hr hm hu (by linarith only [hh])).not_le hlog
      exact hs.short9_amp_barrier h0 ht hu
    linarith only [short9_dual_four hs.law (fun i hi => (hv i hi).1) hs.top ht.le hm hu hy]
  have hy : 5/4 ≤ gaussianM p v t-t := by
    by_contra! hh
    have h1 := gaussian_long_gap hs.law (fun i hi => (hv i hi).1) hs.top t hmt hh.le
    have h2 := long_contact_conflict ht hp (sub_pos.mpr ha)
      (he.symm.trans_lt (gaussianM_deriv_lt_one hs.law v t))
    exact (h1.trans h2).not_le hlog
  linarith only [gap8_five hs.law (fun i hi => (hv i hi).1) hs.top ht.le hmt hy]

theorem PriceSolution.short9_amp_three (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : α-1 ≤ 1/37 ∨ 3.75 ≤ gaussianM p v 0) : (positiveMasses p).card ≤ 3 := by
  by_contra! h
  obtain ⟨t,ht,_,_,_,_,he,hlog,hfail,_⟩ := hs.gap8_five_compact ha h
  exact (hs.short9_amp_contact ha hr t ht he hlog).not_le hfail

theorem PriceSolution.short9_amp_critical (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : α-1 ≤ 1/37 ∨ 3.75 ≤ gaussianM p v 0) (t : ℝ) (ht : 0 < t)
    (he : secantNumerator (logGap (gaussianJ p v)) (gaussianM p v) (α-1) t = 0) :
    deriv (gaussianM p v) t < (α-1)*(gaussianM p v t)^2 := by
  obtain ⟨hm,hc⟩ := gaussianM_smooth hs.law v
  exact secant_contact_reduction (sub_pos.mpr ha) (logGap_zero _ (gaussianJ_pos hs.law v _))
    (fun s _ => gaussianLogGap_deriv hs.law v s) (fun s _ => (hm s).hasDerivAt)
    (fun s _ => (hc s).hasDerivAt) (fun s _ => gaussianM_pos hs.law v s)
    (hs.short9_amp_contact ha hr) ht he

theorem PriceSolution.short9_amp_window (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) :
    let M := gaussianM p v
    let β := α-1
    1/37 < β ∧ M 0 < 3.75 ∧ β*h < α*10.6 ∧
      ∃ t : ℝ, 0 < t ∧ t < 10 ∧ M t < 5 ∧ (M t < 3.75 ∨ M t-t < 1.25) ∧
        1/10 ≤ β*(M t)^2 ∧ β*(M t)^2 < 1 ∧ deriv M t = β*(M t)^2 ∧
        log (1+β*t*M t)/β ≤ logGap (gaussianJ p v) t ∧
        2*(deriv M t)^2 ≤ M t * deriv (deriv M) t := by
  intro M β
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨t,ht,hu,hm,hL,hU,he,hlog,hbad,_⟩ := hs.gap8_five_compact ha h4
  have hor : M t < 3.75 ∨ M t-t < 1.25 := by
    by_contra! h
    have hd := short9_dual_four hs.law (fun i hi => (hv i hi).1) hs.top ht.le h.1 hm.le h.2
    linarith only [hbad,hd]
  have hβ : 1/37 < β := lt_of_not_ge (fun h => h4.not_le (hs.short9_amp_three ha (Or.inl h)))
  have h0 : M 0 < 3.75 := lt_of_not_ge (fun h => h4.not_le (hs.short9_amp_three ha (Or.inr h)))
  refine ⟨hβ,h0,?_,t,ht,hu,hm,hor,hL,hU,he,hlog,hbad⟩
  by_contra! hh
  exact h0.not_le (hs.gap8_entropy_score ha
    ((mul_le_mul_of_nonneg_left short9_amp_threshold (zero_lt_one.trans ha).le).trans hh))

theorem gaussian_short9_order [NeZero n] (ha : 1 < α) (hp : Law p)
    (he : entropy α p = h) (hr : α-1 ≤ 1/37 ∨ α*10.6 ≤ (α-1)*h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ∨
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 := by
  have h (v : Fin n → ℝ) (hs : PriceSolution α h p v) :
      (positiveMasses p).card ≤ 3 := by
    apply hs.short9_amp_three ha
    exact hr.imp_right (fun h0 => hs.gap8_entropy_score ha
      ((mul_le_mul_of_nonneg_left short9_amp_threshold (zero_lt_one.trans ha).le).trans h0))
  rcases hm with hm|hm
  · obtain ⟨v,hs⟩ := min_solution ha hp he hm
    exact h v hs
  rcases ((entropy_nonneg hp ha).trans_eq he).eq_or_lt with h0|hh
  · exact (near_entropy_endpoint ha hp he (Or.inl h0.symm)).trans (by decide)
  rcases (he.symm.trans_le (entropy_le_log hp ha)).eq_or_lt with hu|hu
  · exact (near_entropy_endpoint ha hp he (Or.inr hu)).trans (by decide)
  obtain ⟨v,hs,_⟩ := max_solution ha hh hu hp he hm
  exact h v hs

end Selection