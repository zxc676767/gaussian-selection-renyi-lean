import Orbit12Cut
import Orbit12Tie

/-! Comparison of the inverse lower profiles in two dimensions.
At equality, every winner in the smaller dimension remains optimal
after padding by zeros, and conversely. -/
noncomputable section
open Real Set
namespace Selection

variable {n k : ℕ} [NeZero n] [NeZero k] {α w : ℝ}

theorem orbit12_low_top (k : ℕ) [NeZero k] (hw : w ∈ Icc 0 (orbit11UniformWidth k)) :
    w ∈ Icc 0 (orbit12Top k) := by rw [orbit12_top_uniform];exact hw

theorem orbit12_low_value (ha : 1 < α) (hn : k ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) :
    orbit12Inverse false k α w ≤ orbit12Inverse false n α w := by
  obtain ⟨p,hp⟩ := orbit12_attained false ha (orbit12_low_top k hw)
  obtain ⟨q,hq⟩ := orbit12_attained false ha (orbit12_width_bound (NeZero.pos k) hn hw)
  rw [hp.level ha,hq.level ha]
  exact orbit12_compass ha hp hq
    ((show (positiveSupport p).card ≤ k by simpa using (positiveSupport p).card_le_univ).trans hn)

theorem orbit12_pad (ha : 1 < α) (hn : k ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k))
    (he : orbit12Inverse false k α w = orbit12Inverse false n α w) {p : Fin k → ℝ}
    (hp : Orbit12Winner false α w p) :
    ∃ q : Fin n → ℝ, Orbit12Winner false α w q ∧
      (positiveSupport q).card = (positiveSupport p).card := by
  have hpk : (positiveSupport p).card ≤ k := by simpa using (positiveSupport p).card_le_univ
  obtain ⟨q,hq,hs⟩ := rank_copy hp.1 (hpk.trans hn)
  obtain ⟨r,hr⟩ := orbit12_attained false ha (orbit12_width_bound (NeZero.pos k) hn hw)
  have hr' : IsMaxOn (entropy α) {t | Law t ∧ gaussianWidth t = w} r := hr.2.2
  have hqr : entropy α r = entropy α q :=
    (hr.level ha).symm.trans (he.symm.trans ((hp.level ha).trans (hs.entropy_eq hp.1 hq ha)))
  exact ⟨q,⟨hq,(hs.width_eq hp.1 hq).symm.trans hp.2.1,isMaxOn_iff.mpr
    fun t ht => (isMaxOn_iff.mp hr' t ht).trans_eq hqr⟩,hs.size12.symm⟩

theorem orbit12_low_eq (ha : 1 < α) (hn : k ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) :
    orbit12Inverse false k α w = orbit12Inverse false n α w ↔
      Orbit12Side false n k α w := by
  constructor
  · intro he
    obtain ⟨p,hp⟩ := orbit12_attained false ha (orbit12_low_top k hw)
    obtain ⟨q,hq,hc⟩ := orbit12_pad ha hn hw he hp
    have hpk : (positiveSupport p).card ≤ k := by simpa using (positiveSupport p).card_le_univ
    exact ⟨q,hq,hc.trans_le hpk⟩
  rintro ⟨q,hq,hc⟩
  refine le_antisymm (orbit12_low_value ha hn hw) ?_
  obtain ⟨p,hp⟩ := orbit12_attained false ha (orbit12_low_top k hw)
  rw [hp.level ha,hq.level ha]
  exact orbit12_compass ha hq hp hc

theorem orbit12_low_strict (ha : 1 < α) (hn : k ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) :
    orbit12Inverse false k α w < orbit12Inverse false n α w ↔
      α < orbit12Cut n k w := by
  rw [(orbit12_low_value ha hn hw).lt_iff_ne,ne_eq,orbit12_low_eq ha hn hw,
    orbit12_cut_small (NeZero.pos k) hn hw ha,not_le]

end Selection
