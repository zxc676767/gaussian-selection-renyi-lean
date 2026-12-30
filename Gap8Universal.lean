import Gap8Middle
import Gap8Twelve
import Gap8Shape

/-! Uniform contact exclusion on the entire low-order interval. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.gap8_all_compact (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) :
    let m := gaussianM p v
    let K := logGap (gaussianJ p v)
    let β := α-1
    ∃ t : ℝ, 0 < t ∧ t < 43/4 ∧ m t < 12 ∧
      1/10 ≤ β*(m t)^2 ∧ deriv m t = β*(m t)^2 ∧
      log (1+β*t*m t)/β ≤ K t ∧ 2*(deriv m t)^2 ≤ m t * deriv (deriv m) t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  intro m K β
  obtain ⟨t,ht,_,_,hr,he,hlog,hfail,_⟩ := hs.four_tight ha h4
  have hmt : m t < 12 := by
    by_contra! hm
    have hy : 5/4 < m t-t := hr.resolve_left (fun h => by
      have h' : m t < 5 := h.1
      linarith only [h',hm])
    have hhi := gap8_twelve hs.law (fun i hi => (hv i hi).1) hs.top ht.le hm hy.le
    linarith only [hfail,hhi]
  have ht' : t < 43/4 := by
    rcases hr with h|h
    · linarith only [h.2]
    change 5/4 < m t-t at h
    linarith only [h,hmt]
  exact ⟨t,ht,ht',hmt,(hs.near_curvature ht.le).trans_eq he,he,hlog,hfail⟩

theorem PriceSolution.gap8_all_contact (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : α-1 ≤ 1/250) (t : ℝ) (ht : 0 < t)
    (he : deriv (gaussianM p v) t = (α-1)*(gaussianM p v t)^2)
    (hlog : log (1+(α-1)*t*gaussianM p v t)/(α-1) ≤ logGap (gaussianJ p v) t) :
    gaussianM p v t * deriv (deriv (gaussianM p v)) t < 2*(deriv (gaussianM p v) t)^2 := by
  have hm := gaussianM_pos hs.law v t
  have hlow := (hs.near_curvature ht.le).trans_eq he
  have hmt : 5 ≤ gaussianM p v t := by
    by_contra! h
    have hsq : (gaussianM p v t)^2 < 5^2 :=
      pow_lt_pow_left₀ h hm.le (by decide)
    linarith only [hlow,hsq,mul_le_mul_of_nonneg_right hr (sq_nonneg (gaussianM p v t))]
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hy : 5/4 ≤ gaussianM p v t-t := by
    by_contra! hh
    have h1 := gaussian_long_gap hs.law (fun i hi => (hv i hi).1) hs.top t
      (by linarith only [hmt]) hh.le
    have h2 := long_contact_conflict ht hm (sub_pos.mpr ha)
      (he.symm.trans_lt (gaussianM_deriv_lt_one hs.law v t))
    exact (h1.trans h2).not_le hlog
  rcases le_total (gaussianM p v t) 12 with hu|hu
  · linarith only [gap8_middle hs.law (fun i hi => (hv i hi).1) hs.top ht.le hmt hu hy,
      he,mul_le_mul_of_nonneg_right hr (sq_nonneg (gaussianM p v t))]
  linarith only [gap8_twelve hs.law (fun i hi => (hv i hi).1) hs.top ht.le hu hy]

theorem PriceSolution.gap8_all_three (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : α-1 ≤ 1/250) : (positiveMasses p).card ≤ 3 := by
  by_contra! h
  obtain ⟨t,ht,_,_,_,he,hlog,hfail⟩ := hs.gap8_all_compact ha h
  exact (hs.gap8_all_contact ha hr t ht he hlog).not_le hfail

theorem PriceSolution.gap8_all_critical (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : α-1 ≤ 1/250) (t : ℝ) (ht : 0 < t)
    (he : secantNumerator (logGap (gaussianJ p v)) (gaussianM p v) (α-1) t = 0) :
    deriv (gaussianM p v) t < (α-1)*(gaussianM p v t)^2 := by
  obtain ⟨hm,hc⟩ := gaussianM_smooth hs.law v
  exact secant_contact_reduction (sub_pos.mpr ha) (logGap_zero _ (gaussianJ_pos hs.law v _))
    (fun s _ => gaussianLogGap_deriv hs.law v s) (fun s _ => (hm s).hasDerivAt)
    (fun s _ => (hc s).hasDerivAt) (fun s _ => gaussianM_pos hs.law v s)
    (hs.gap8_all_contact ha hr) ht he

end Selection
