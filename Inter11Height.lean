import Full10Closed

noncomputable section
open Real Set Profiles
namespace Selection

/-- The common chord furnishes a lower threshold on the original score
at any point at or above the weighted height. -/
theorem inter11_height {β p t x s Λ m S : ℝ} {k : ℝ → ℝ}
    (hb : 0 < β) (hp : 0 < p) (hx : 0 < x) (hs : 0 < s) (hm : 0 < m) (hS : 0 < S)
    (hl : k x = p) (ht : k s = t + k x)
    (he : β*x = Λ*(exp (β*p)-1))
    (ha : gapSecant k β x ≤ gapSecant k β s)
    (h : Λ*S ≤ S*exp (β*t)/m) :
    log (1+β*s*m)/β ≤ k s := by
  have hh : Λ*m ≤ exp (β*t) := by
    apply le_of_mul_le_mul_left _ hS
    linarith only [(le_div_iff₀ hm).mp h]
  have h0 := (le_div_iff₀ hs).mp ha
  unfold gapSecant at h0
  rw [div_mul_eq_mul_div,div_le_iff₀ hx] at h0
  have h1 := mul_le_mul_of_nonneg_left h0 (exp_pos (β*k s)).le
  have h2 : exp (β*k s)*exp (-β*k x) = exp (β*t) := by
    rw [← exp_add,ht]
    congr 1
    ring
  have h3 : exp (β*k s)*exp (-β*k s) = 1 := by
    rw [← exp_add,show β*k s + -β*k s = 0 by ring,exp_zero]
  have h4 : exp (β*k s) = exp (β*t)*exp (β*p) := by
    rw [← exp_add,ht,hl,mul_add]
  have h5 := mul_le_mul_of_nonneg_right hh
    (mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb hp))) hs).le
  rw [div_le_iff₀ hb,log_le_iff_le_exp (by positivity),mul_comm (k s)]
  apply le_of_mul_le_mul_right _ hx
  linarith only [h1,h5,congrArg (·*s) h2,congrArg (·*x) h3,congrArg (·*s) h4,
    congrArg (·*(m*s)) he]

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

/-- At a nonregular high point above the chord, the Fisher upper bound
is smaller than (α−1) M² by at least the reciprocal support size. -/
theorem PriceSolution.inter11_high (hs : PriceSolution α h p v) (ha : 1 < α)
    {x y s t u S Λ : ℝ} (hu : 0 < u) (hx : 0 < x) (hy : 0 < y)
    (hz : s ∈ Icc x (x+y)) (hS : 0 < S)
    (hl : logGap (gaussianJ p v) x = u)
    (ht : logGap (gaussianJ p v) s = t + logGap (gaussianJ p v) x)
    (he : (α-1)*x = Λ*(exp ((α-1)*u)-1))
    (heq : gapSecant (logGap (gaussianJ p v)) (α-1) x =
      gapSecant (logGap (gaussianJ p v)) (α-1) (x+y))
    (hL : Λ*S ≤ S*exp ((α-1)*t)/gaussianM p v s)
    (hm : 5 ≤ gaussianM p v s) (hd : gaussianM p v s-s ≤ 5/4) :
    1 ≤ (α-1)*(gaussianM p v s)^2 := by
  have ht0 := hx.trans_le hz.1
  have hb := sub_pos.mpr ha
  have harc := reg8_arc (gaussianLogGap_deriv hs.law v)
    (fun t => ((gaussianM_smooth hs.law v).1 t).hasDerivAt)
    (hs.full10_critical ha (hs.full10_window quad10_closed)) hb hx
    (lt_add_of_pos_right x hy) heq hz
  rw [← heq] at harc
  have hu' := inter11_height hb hu hx ht0 (gaussianM_pos hs.law v s) hS hl ht he harc hL
  by_contra! h
  obtain ⟨_,_,_,hv⟩ := hs.price
  have h1 := gaussian_long_gap hs.law (fun i hi => (hv i hi).1) hs.top s hm hd
  have h2 := long_contact_conflict ht0 (gaussianM_pos hs.law v s) hb h
  exact (h1.trans h2).not_le hu'

end Selection
