import SecantCrossing

/-! Pointwise control of a logarithmic derivative only below a threshold.
Above the threshold its derivative may have either sign. -/
noncomputable section
open Set Real
namespace Selection
variable {g f : ℝ → ℝ} {a b B β W z L : ℝ}

theorem profile_cross_level (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Icc a b, g t < B → 0 < deriv g t)
    {s t r : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s < t) (hr : r < B) (h : r ≤ g s) : r < g t := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hc : ContinuousOn (fun x => r - g x) (Icc s t) :=
    continuousOn_const.sub (hg.mono hsub)
  suffices hh : r - g t < 0 from sub_neg.mp hh
  refine neg_crossing_strict (f := fun x => r - g x) hst hc (sub_nonpos.mpr h) ?_
  intro x hx he
  have hp := hd x (hsub hx) ((sub_eq_zero.mp he).symm.trans_lt hr)
  have hdiff : DifferentiableAt ℝ g x := by
    by_contra hh
    exact hp.ne' (deriv_zero_of_not_differentiableAt hh)
  rw [(hdiff.hasDerivAt.const_sub r).deriv]
  exact neg_neg_of_pos hp

theorem profile_slope_split (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Icc a b, g t < B → 0 < deriv g t)
    (hgu : ∀ t ∈ Icc a b, g t ≤ β)
    (hf : ∀ t ∈ Icc a b, 0 < f t) (hL : 0 < L)
    (hz : z ∈ Icc a b) (hgz : 0 < g z) (hW : 1 ≤ W) (hβ : 0 < β)
    (hB : 0 < B) (hBW : β ≤ W * B) :
    ∃ P : ℝ, 0 < P ∧
      (∀ t ∈ Icc a z, f t ≤ L → f t * g t ≤ P) ∧
      (∀ t ∈ Icc z b, L ≤ f t → P ≤ W * (f t * g t)) := by
  have hh (t : ℝ) (ht : t ∈ Icc z b) : min (g z) B ≤ g t := by
    rcases ht.1.eq_or_lt with e | h
    · subst t
      exact min_le_left _ _
    by_contra! hlt
    have hu := lt_min_iff.mp hlt
    exact (lt_irrefl _) (profile_cross_level hg hd hz ⟨hz.1.trans ht.1,ht.2⟩ h hu.2 hu.1.le)
  have hp (t : ℝ) (ht : t ∈ Icc z b) (h : L ≤ f t) : L * min (g z) B ≤ f t * g t :=
    mul_le_mul h (hh t ht) (le_min hgz.le hB.le) (hL.le.trans h)
  rcases lt_or_ge (g z) B with h|h
  · refine ⟨L * g z,mul_pos hL hgz,?_,?_⟩
    · intro t ht hf'
      have ht' : t ∈ Icc a b := ⟨ht.1,ht.2.trans hz.2⟩
      have hle : g t ≤ g z := by
        rcases ht.2.eq_or_lt with e|h'
        · rw [e]
        by_contra! hlt
        exact (lt_irrefl _) (profile_cross_level hg hd ht' hz h' h hlt.le)
      exact (mul_le_mul_of_nonneg_left hle (hf _ ht').le).trans
        (mul_le_mul_of_nonneg_right hf' hgz.le)
    intro t ht hft
    have hu := hp t ht hft
    rw [min_eq_left h.le] at hu
    exact hu.trans (le_mul_of_one_le_left ((mul_pos hL hgz).le.trans hu) hW)
  refine ⟨L * β,mul_pos hL hβ,?_,?_⟩
  · intro t ht hft
    have ht' : t ∈ Icc a b := ⟨ht.1,ht.2.trans hz.2⟩
    exact (mul_le_mul_of_nonneg_left (hgu _ ht') (hf _ ht').le).trans
      (mul_le_mul_of_nonneg_right hft hβ.le)
  intro t ht hft
  have hu := hp t ht hft
  rw [min_eq_right h] at hu
  refine (mul_le_mul_of_nonneg_left hBW hL.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu (zero_le_one.trans hW)

end Selection
