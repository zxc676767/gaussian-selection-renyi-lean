import Min12Restriction

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

/-- A derivative multiplied by an arbitrary positive weight. -/
def Min12Weighted (f g : ℝ → ℝ) :=
  ∀ t, ∃ w > (0:ℝ), HasDerivAt f (w * g t) t

variable {f g k : ℝ → ℝ} {a b c d : ℝ}

theorem min12_weighted_mvt (hf : Min12Weighted f g) (hab : a < b) :
    ∃ t ∈ Ioo a b, (f a < f b → 0 < g t) ∧ (f b < f a → g t < 0) := by
  have hh (s : ℝ) : HasDerivAt f (deriv f s) s := by
    obtain ⟨w,_,hw⟩ := hf s
    rwa [hw.deriv]
  obtain ⟨t,ht,hz⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab
    (fun s _ => (hh s).continuousAt.continuousWithinAt) (fun s _ => hh s)
  obtain ⟨w,hw,hw'⟩ := hf t
  rw [hw'.deriv] at hz
  refine ⟨t,ht,fun h => pos_of_mul_pos_right ?_ hw.le,
    fun h => neg_of_mul_neg_right ?_ hw.le⟩
  · rw [hz]
    exact div_pos (sub_pos.mpr h) (sub_pos.mpr hab)
  rw [hz]
  exact div_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hab)

/-- Three weighted mean-value steps preclude the pattern 0,−,+,−.
No derivative estimates for the weights are needed. -/
theorem min12_weighted_three (hf : Min12Weighted f g) (hg : Min12Weighted g k)
    (hk : ∀ t, ∃ v, HasDerivAt k v t ∧ (t ∈ Ioo a d → 0 ≤ v))
    (hab : a < b) (hbc : b < c) (hcd : c < d) (ha : f a = 0)
    (hb : f b < 0) (hd : f d < 0) : f c < 0 := by
  by_contra! hc
  obtain ⟨x,hx,_,hx'⟩ := min12_weighted_mvt hf hab
  obtain ⟨y,hy,hy',_⟩ := min12_weighted_mvt hf hbc
  obtain ⟨z,hz,_,hz'⟩ := min12_weighted_mvt hf hcd
  have hg1 := hx' (hb.trans_eq ha.symm)
  have hg2 := hy' (hb.trans_le hc)
  have hg3 := hz' (hd.trans_le hc)
  obtain ⟨r,hr,hr',_⟩ := min12_weighted_mvt hg (hx.2.trans hy.1)
  obtain ⟨s,hs,_,hs'⟩ := min12_weighted_mvt hg (hy.2.trans hz.1)
  have hk1 := hr' (hg1.trans hg2)
  have hk2 := hs' (hg3.trans hg2)
  have hM : Min12Weighted k (deriv k) := by
    intro t
    obtain ⟨v,hv,_⟩ := hk t
    exact ⟨1,one_pos,by rwa [one_mul,hv.deriv]⟩
  obtain ⟨t,ht,_,ht'⟩ := min12_weighted_mvt hM (hr.2.trans hs.1)
  obtain ⟨v,hv,hh⟩ := hk t
  have hh' := ht' (hk2.trans hk1)
  rw [hv.deriv] at hh'
  exact hh'.not_le (hh ⟨hx.1.trans (hr.1.trans ht.1),ht.2.trans (hs.2.trans hz.2)⟩)

end Selection
