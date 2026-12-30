import Cross9Initial

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection
variable {f g a b c : ℝ → ℝ} {x y : ℝ}

def Cross9Up (f : ℝ → ℝ) := ∀ ⦃x y⦄, x < y → 0 ≤ f x → 0 < f y

theorem cross9_step (hf : Differentiable ℝ f) (hl : Tendsto f atBot (𝓝 0))
    (ha : Continuous a) (hb : Continuous b) (he : ∀ᶠ z in atBot, b z < 0)
    (ha0 : ∀ z, 0 ≤ a z) (hc : ∀ z, 0 < c z)
    (hp : ∀ z, f z = 0 → 0 < a z)
    (heq : ∀ z, a z*deriv f z = b z*f z+c z*g z)
    (hxy : x < y) (hx : 0 ≤ f x)
    (hg : ∀ u v, u < v → v ≤ y → 0 ≤ g u → 0 < g v) : 0 < f y := by
  have hgx : 0 ≤ g x := by
    by_contra! hh
    have hg' z (hz : z ≤ x) : g z < 0 := by
      rcases hz.eq_or_lt with he'|hh'
      · exact he' ▸ hh
      exact lt_of_not_ge fun h => (not_lt_of_ge (hg z x hh' hxy.le h).le) hh
    have hn := cross9_left hf.neg (by simpa using hl.neg : Tendsto (-f) atBot (𝓝 0))
      (y := x) (by
        filter_upwards [he,eventually_le_atBot x] with z hz hz'
        intro hfz
        rw [neg_nonpos] at hfz
        rw [(hf z).hasDerivAt.neg.deriv,neg_pos]
        apply neg_of_mul_neg_right _ (ha0 z)
        rw [heq]
        exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg hz.le hfz)
          (mul_neg_of_pos_of_neg (hc z) (hg' z hz'))) (by
        intro z hz hfz
        rw [neg_eq_zero] at hfz
        rw [(hf z).hasDerivAt.neg.deriv,neg_pos]
        apply neg_of_mul_neg_right _ (ha0 z)
        rw [heq,hfz,mul_zero,zero_add]
        exact mul_neg_of_pos_of_neg (hc z) (hg' z hz))
    exact (not_lt_of_ge hx) (neg_pos.mp hn)
  have hd z (hz : z ∈ Ioc x y) : b z*f z < a z*deriv f z := by
    rw [heq]
    exact lt_add_of_pos_right _ (mul_pos (hc z) (hg x z hz.1 hz.2 hgx))
  have hr {t : ℝ} (ht : x ≤ t) (hty : t ≤ y) (htp : 0 < f t) : 0 < f y := by
    rcases hty.eq_or_lt with h|h
    · exact h ▸ htp
    apply cross9_rise hf h htp
    intro z hz he'
    have hin := hd z ⟨ht.trans_lt hz.1,hz.2⟩
    rw [he',mul_zero] at hin
    exact pos_of_mul_pos_right hin (ha0 z)
  rcases hx.eq_or_lt with hh|hh
  · obtain ⟨t,ht,htp⟩ := cross9_initial hf ha hb hxy hh.symm (hp x hh.symm) hd
    exact hr ht.1.le ht.2 htp
  exact hr le_rfl hxy.le hh

end Selection
