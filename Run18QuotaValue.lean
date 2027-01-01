import Run18QuotaApprox

/-! A sharp consequence of the power sum constraints near order one. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {u : ℝ}

theorem quota18_value (hn : 1 < n) (hp : Law p) (hu : u ∈ Ioo (0:ℝ) (1/2))
    (he : Quota18Powers p u) :
    gaussianWidth p ≤ √2 * bin18G u := by
  have hc : IsCompact {p : Fin n → ℝ | Law p} := isCompact_stdSimplex (Fin n)
  have hf := hc.uniformContinuousOn_of_continuous (gaussianWidth_continuous n)
  by_contra! h
  have hε := sub_pos.mpr h
  obtain ⟨d,hd,hd'⟩ := Metric.uniformContinuousOn_iff_le.mp hf _ (half_pos hε)
  obtain ⟨q,r,hq,hr,hw,hdq,hv⟩ := quota18_approx hn hp hu he hd
  have hdist := hd' q hq r hr hdq
  rw [Real.dist_eq] at hdist
  linarith only [hw,hv,hε,(le_abs_self _).trans hdist]

theorem quota18_best (hn : 1 < n) (hu : u ∈ Ioo (0:ℝ) (1/2)) :
    IsGreatest (gaussianWidth '' {p : Fin n → ℝ | Law p ∧ Quota18Powers p u})
      (√2 * bin18G u) := by
  constructor
  · let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,hn⟩
    have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    have ht : u ∈ Ioo (0:ℝ) 1 := ⟨hu.1, by linarith only [hu.2]⟩
    refine ⟨quota18Vec i j u,⟨quota18_vec_law _ _ (Ioo_subset_Icc_self ht),?_⟩,
      (mix18_binary hij.symm ht).1⟩
    intro a ha _
    exact le_of_eq (quota18_pair_sum hij u (f := fun t => t^a)
      (Real.zero_rpow (zero_lt_one.trans ha).ne')).symm
  rintro _ ⟨p,⟨hp,he⟩,rfl⟩
  exact quota18_value hn hp hu he

end Selection
