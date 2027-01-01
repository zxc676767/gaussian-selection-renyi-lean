import Run18ApexEnds

/-! Quantitative form of the support law on both unbounded ranges.
All comparisons are simultaneous in dimension, level and optimizer. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {b h : ℝ} {p : Fin n → ℝ}

theorem apex18_bound (d : ℝ) (hd : 0 ≤ d) : crest18U d < 4 := by
  have hz := dagger18_point.bounds
  rcases le_total d (floor18Z/2) with he|he
  · exact (crest18_root ⟨hd,he⟩).bounds.2.trans_lt (hz.2.1.trans (by norm_num))
  rw [crest18_end he]
  exact max_lt (by linarith only [hz.1,hz.2.1,hd]) (by norm_num)

theorem apex18_uniform (hb : b ∈ Ioc (0:ℝ) (1/5)) (hh : 0 < h)
    (hp : Orbit11Opt false (1+b) h p)
    (hu : 4 ≤ max (rare18T b h) 0 ∨ 4 ≤ floor18T b h) :
    apex18Goal n b h = floor18T b h ∧
    |floor18U (positiveSupport p).card b - apex18Goal n b h| ≤ 2*b*log 2 := by
  have hv := apex18_basic hb.1 hp
  have hf := hv.1.trans hv.2
  have ht : 0 ≤ floor18T b h := mul_nonneg (by linarith only [hb.1]) hh.le
  have hs : crest18U (max (rare18T b h) 0) ≤ floor18T b h := by
    rcases hu with h₁|h₁
    · have hz := dagger18_point.bounds
      have he : floor18Z ≤ max (rare18T b h) 0 := by linarith only [hz.1,hz.2.1,h₁]
      rw [crest18_end ((half_le_self floor18_z_pos.le).trans he),
        max_eq_right (sub_nonpos.mpr he)]
      exact ht
    exact (apex18_bound _ (le_max_right _ _)).le.trans h₁
  have hg : apex18Goal n b h = floor18T b h := by
    rw [apex18Goal,max_eq_left hs,min_eq_right hf]
  refine ⟨hg,?_⟩
  rw [hg,abs_of_nonneg (sub_nonneg.mpr hv.1),sub_le_iff_le_add,add_comm]
  rcases hu with h₁|h₁
  · have hr := apex18_deep ⟨hb.1,by linarith only [hb.2]⟩ hh h₁ hp
    rw [hr,floor18U,Nat.cast_ofNat]
    exact le_add_of_nonneg_left ht
  exact apex18_standard hb.1 hh hp (apex18_high hb hp h₁)

end Selection
