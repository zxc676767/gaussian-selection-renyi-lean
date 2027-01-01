import Grow18Compact
import Cut18Bound

/-! Strict positivity on the entire punctured domain of each support
cut and uniform separation from zero away from the width origin. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k : ℕ} [NeZero n] {a w ε : ℝ}

theorem grow18_full (n : ℕ) [NeZero n] (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (1:ℝ), ∀ w ≥ ε, ∀ p : Fin n → ℝ,
      Orbit12Winner false a w p → (positiveSupport p).card = n := by
  have h := grow18_away n hε
  unfold Grow18Event at h
  filter_upwards [h,self_mem_nhdsWithin] with a ha ha'
  intro w hw p hp
  exact ha p ⟨hp.1,hw.trans_eq hp.2.1.symm⟩ ((orbit12_dual ha').mp hp).2

theorem grow18_uniform (n : ℕ) [NeZero n] (hε : 0 < ε) :
    ∃ b > (1:ℝ), ∀ k, 0 < k → k < n → ∀ w ∈ Icc ε (orbit11UniformWidth k),
      b < orbit12Cut n k w := by
  obtain ⟨b,hb,h⟩ := ((show ∀ᶠ a in 𝓝[>] (1:ℝ), a ∈ Ioi 1 from
    self_mem_nhdsWithin).and (grow18_full n hε)).exists
  refine ⟨b,hb,?_⟩
  intro k hk hn w hw
  by_contra! he
  obtain ⟨p,hp,hc⟩ := (orbit12_cut_small hk hn.le ⟨hε.le.trans hw.1,hw.2⟩ hb).mpr he
  change (positiveSupport p).card ≤ k at hc
  exact hn.not_le ((h w hw.1 p hp).symm.trans_le hc)

theorem grow18_cut (hk : 0 < k) (hn : k < n)
    (hw : w ∈ Ioc 0 (orbit11UniformWidth k)) :
    orbit12Cut n k w ∈ Ioo 1 triadOrder := by
  obtain ⟨b,hb,h⟩ := grow18_uniform n hw.1
  exact ⟨hb.trans (h k hk hn w ⟨le_rfl,hw.2⟩),
    cut18_strict hk hn.le ⟨hw.1.le,hw.2⟩⟩

theorem grow18_integral [NeZero k] (hn : k < n)
    (hw : w ∈ Ioc 0 (orbit11UniformWidth k)) :
    orbit12Quadrature n k w (triadOrder-1) ∈ Ioo 0 (triadOrder-1) := by
  have h := grow18_cut (NeZero.pos k) hn hw
  rw [cut18_paper hn.le ⟨hw.1.le,hw.2⟩]
  exact ⟨sub_pos.mpr h.1,sub_lt_sub_right h.2 _⟩

end Selection
