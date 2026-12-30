import ProfileRolle

/-! A doubly normalized exponential mean determines the signs of the
three defects. A bound on positive logarithmic slopes is automatic above
the truncation, even without convexity in that region. -/
noncomputable section
open Real Set
namespace Selection

theorem profile_shape {a f g : ℝ → ℝ} {p q x y β Λ S W : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hβ : 0 < β) (hS : 0 < S) (hW : 1 ≤ W)
    (h0 : f 0 = 1)
    (hx : β*x = Λ*(exp (β*p) - 1)) (hy : β*y = Λ*(1 - exp (-(β*q))))
    (ha0 : a (-p) = 0) (ha1 : a 0 = x) (ha2 : a q = x+y)
    (ha : ∀ t ∈ Icc (-p) q, HasDerivAt a (f t * exp (-(β*t)) / S) t)
    (hpos : ∀ t ∈ Icc (-p) q, 0 < f t) (hf : ∀ t ∈ Icc (-p) q, HasDerivAt f (f t * g t) t)
    (hg : ContinuousOn g (Icc (-p) q)) (hgu : ∀ t ∈ Icc (-p) q, g t ≤ β)
    (hd : ∀ t ∈ Icc (-p) q, g t < β/W → 0 < deriv g t) :
    1 < Λ*S ∧ Λ*S < f (-p) ∧ g (-p) < 0 ∧
    ∃ z P : ℝ, 0 ≤ z ∧ z ≤ q ∧ 0 < P ∧ f z = Λ*S ∧
      (∀ t ∈ Icc 0 z, f t ≤ Λ*S ∧ f t*g t ≤ P) ∧
      (∀ t ∈ Icc z q, Λ*S ≤ f t ∧ P ≤ W*(f t*g t)) := by
  have hleft : Icc (-p) 0 ⊆ Icc (-p) q := Icc_subset_Icc_right hq.le
  have hright : Icc 0 q ⊆ Icc (-p) q := Icc_subset_Icc_left (neg_nonpos.mpr hp.le)
  obtain ⟨r,hr,hfr⟩ := profile_equal_point (Λ := Λ) (neg_neg_of_pos hp) hβ hS
    (fun t ht => ha t (hleft ht)) (by simpa [ha0,ha1] using hx)
  obtain ⟨z,hz,hfz⟩ := profile_equal_point (Λ := Λ) hq hβ hS
    (fun t ht => ha t (hright ht)) (by simpa [ha1,ha2] using hy)
  have hw := zero_lt_one.trans_le hW
  have hB := div_pos hβ hw
  obtain ⟨hmid,htop,ht,hu,hl,hr'⟩ :=
    profile_turn hB hr hz hfr hfz hpos hf hg hd
  rw [h0] at hmid
  obtain ⟨P,hP,hlP,hrP⟩ := profile_slope_split (hg.mono hright)
    (fun t ht => hd t (hright ht)) (fun t ht => hgu t (hright ht))
    (fun t ht => hpos t (hright ht)) (zero_lt_one.trans hmid)
    (Ioo_subset_Icc_self hz) hu hW hβ hB (by rw [mul_div_cancel₀ _ hw.ne'])
  exact ⟨hmid,htop,ht,z,P,hz.1.le,hz.2.le,hP,hfz,
    fun t h => ⟨hl t h,hlP t h (hl t h)⟩,
    fun t h => ⟨hr' t h,hrP t h (hr' t h)⟩⟩

end Selection
