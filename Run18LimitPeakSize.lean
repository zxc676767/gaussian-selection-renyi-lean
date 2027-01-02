import Run18LimitPeakCard

/-! At the transition, the two families coincide precisely in dimension two. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c : ℕ} {p : Fin (c+1) → ℝ} {i j : Fin (c+1)} {m t : ℝ}


theorem limitpeak18_strict (hc : 1 ≤ c) (hh : 2*√(c:ℝ) < m) :
    1 < splitgain18Big c m := by
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  unfold splitgain18Big
  linarith only [hh,splitgain18_sqrt hc',sqrt_nonneg (m^2-4*(c:ℝ))]

theorem limitpeak18_double : limitpeak18Maxima 1 2 = {limitpeak18Equal 1 2} := by
  have he : (2:ℝ) = splitgain18Threshold ↑(1:ℕ) := by rw [Nat.cast_one,splitgain18_two]
  rw [limitpeak18_tie (by decide) (by norm_num) he]
  apply Set.union_eq_self_of_subset_right
  rintro _ ⟨i,rfl⟩
  apply mem_singleton_iff.mpr
  funext k
  norm_num [limitpeak18Split,limitpeak18Equal,splitgain18Big]

theorem limitpeak18_tie_count (hc : 1 < c) (hm : 0 < m)
    (he : m = splitgain18Threshold c) : (limitpeak18Maxima c m).ncard = c+2 := by
  have hc' : 1 < (c:ℝ) := by exact_mod_cast hc
  have ht := limitpeak18_strict hc.le ((splitgain18_location hc').1.trans_eq he.symm)
  rw [limitpeak18_tie hc.le hm he,ncard_union_eq (limitpeak18_disjoint hc.le ht m)
    (finite_singleton _) (finite_range _),ncard_singleton,limitpeak18_range _ ht]
  omega

end Selection
