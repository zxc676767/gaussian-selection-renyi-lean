import Run18TailMomentMarked

/-! The top power alone gives a positive dimension-free lower
bound on any limiting scaled mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u h w m v z : ℝ}

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ} {b f : ι → ℝ}

theorem tailspectrum18_rough {x : ℝ} (s : TailMoment18 u h x w) :
    1-exp (-(u*h)) ≤ (1+u)*x := by
  have ht := tailmass18_top (sub_nonneg.mpr s.tail.2.le) s.pos
  have hs := mul_nonneg s.weight.1 (rpow_nonneg s.tail.1.le (1+u))
  linarith only [s.power,ht,hs]

theorem tailspectrum18_positive [F.NeBot] {X W : ι → ℝ}
    (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hs : ∀ᶠ i in F, TailMoment18 (b i) (f i) (X i) (W i))
    (ht : Tendsto (fun i => X i/centerlaw18R (b i)) F (𝓝 v)) : 0 < v := by
  have hu := ((tendsto_nhdsWithin_iff.mp hb).1.const_add 1).mul ht
  rw [add_zero,one_mul] at hu
  apply (mul_pos hp centerlaw18_pos).trans_le
  apply le_of_tendsto_of_tendsto (centerlaw18_deficit hb hm) hu
  filter_upwards [hs] with i hi
  change _ ≤ (1+b i)*(X i/centerlaw18R (b i))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (tailspectrum18_rough hi) (centerlaw18_radius _).le

end Selection
