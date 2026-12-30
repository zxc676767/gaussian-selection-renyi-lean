import Low10All
import Short9Floor

/-! Contact inequalities for all positive orders above one.
Full10Window also isolates the small-order analytic route. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

def Full10Window (α : ℝ) (p v : Fin n → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → gaussianM p v t ≤ 5 →
    deriv (gaussianM p v) t = (α-1)*(gaussianM p v t)^2 →
    log (1+(α-1)*t*gaussianM p v t)/(α-1) ≤ logGap (gaussianJ p v) t →
    gaussianM p v t * deriv (deriv (gaussianM p v)) t < 2*(deriv (gaussianM p v) t)^2

theorem PriceSolution.full10_window (hs : PriceSolution α h p v) (ht : Slide10Test) :
    Full10Window α p v := by
  intro t hpos hm _ _
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨ε,hε,hh⟩ := low10_margin ht
  have he := hh hs.law (fun i hi => (hv i hi).1) hs.top hpos.le hm
  linarith only [he,mul_pos hε (gaussianM_pos hs.law v t)]

theorem PriceSolution.full10_small (hs : PriceSolution α h p v) (ha : 1 < α)
    (hb : α-1 ≤ 1/37) : Full10Window α p v :=
  fun t ht _ => hs.short9_amp_contact ha (Or.inl hb) t ht

theorem PriceSolution.full10_contact (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : Full10Window α p v) (t : ℝ) (ht : 0 < t)
    (he : deriv (gaussianM p v) t = (α-1)*(gaussianM p v t)^2)
    (hlog : log (1+(α-1)*t*gaussianM p v t)/(α-1) ≤ logGap (gaussianJ p v) t) :
    gaussianM p v t * deriv (deriv (gaussianM p v)) t < 2*(deriv (gaussianM p v) t)^2 := by
  rcases le_total (gaussianM p v t) 5 with hu|hmt
  · exact hr t ht hu he hlog
  have hp := gaussianM_pos hs.law v t
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hy : 5/4 ≤ gaussianM p v t-t := by
    by_contra! hh
    have h1 := gaussian_long_gap hs.law (fun i hi => (hv i hi).1) hs.top t hmt hh.le
    have h2 := long_contact_conflict ht hp (sub_pos.mpr ha)
      (he.symm.trans_lt (gaussianM_deriv_lt_one hs.law v t))
    exact (h1.trans h2).not_le hlog
  linarith only [gap8_five hs.law (fun i hi => (hv i hi).1) hs.top ht.le hmt hy]

theorem PriceSolution.full10_three (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : Full10Window α p v) : (positiveMasses p).card ≤ 3 := by
  by_contra! h
  obtain ⟨t,ht,_,_,_,_,he,hlog,hfail,_⟩ := hs.gap8_five_compact ha h
  exact (hs.full10_contact ha hr t ht he hlog).not_le hfail

theorem PriceSolution.full10_critical (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : Full10Window α p v) (t : ℝ) (ht : 0 < t)
    (he : secantNumerator (logGap (gaussianJ p v)) (gaussianM p v) (α-1) t = 0) :
    deriv (gaussianM p v) t < (α-1)*(gaussianM p v t)^2 := by
  obtain ⟨hm,hc⟩ := gaussianM_smooth hs.law v
  exact secant_contact_reduction (sub_pos.mpr ha) (logGap_zero _ (gaussianJ_pos hs.law v _))
    (fun s _ => gaussianLogGap_deriv hs.law v s) (fun s _ => (hm s).hasDerivAt)
    (fun s _ => (hc s).hasDerivAt) (fun s _ => gaussianM_pos hs.law v s)
    (hs.full10_contact ha hr) ht he

end Selection
