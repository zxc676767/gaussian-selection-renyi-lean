import Run18MassCutRoot
import Run18MassCutLength

/-! Recover each Gaussian mass by a length formula throughout its branch. Both formulas recover the uniform mass at zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ} {f w : ℝ → ℝ}

theorem masscut18_zero (m : ℕ) : masscost18F m 0 = masscut18U m := by
  have ht := twinsecant18_total zero_lt_one m 0
  have he : orbit11C 1 0 m (1/2) 0 = orbit11A 1 0 m (1/2) 0 := by simp [orbit11A,orbit11C]
  rw [he,Nat.cast_one] at ht
  rw [masscost18_kernel,masscut18U,eq_div_iff (by positivity : (1:ℝ) + m ≠ 0)]
  linarith only [ht]

theorem masscut18_nonpos (ha : 1 < α) (hm : 0 < m) (hd : d ≤ 0) :
    masscut18L m α (twinlevel18H 1 m α d) = masscost18F m d := by
  apply masscut18_left ha hm _ (masscut18_eq ha hm d)
  exact ⟨(masscut18_bounds hm d).1.le,((masscost18_strict hm).monotone hd).trans_eq
    (masscut18_zero m)⟩

theorem masscut18_nonneg (ha : 1 < α) (hm : 0 < m) (hd : 0 ≤ d) :
    masscut18R m α (twinlevel18H 1 m α d) = masscost18F m d := by
  apply masscut18_right ha hm _ (masscut18_eq ha hm d)
  exact ⟨(masscut18_zero m).symm.trans_le ((masscost18_strict hm).monotone hd),
    (masscut18_bounds hm d).2.le⟩

theorem masscut18_result (ha : 1 < α) (hm : 0 < m) :
    masscut18L m α (log (1+(m:ℝ))) = masscut18U m ∧
      masscut18R m α (log (1+(m:ℝ))) = masscut18U m := by
  have hz := twinlevel18_zero zero_lt_one hm ha
  rw [Nat.cast_one] at hz
  rw [← hz,masscut18_nonpos ha hm le_rfl,masscut18_nonneg ha hm le_rfl,masscut18_zero]
  exact ⟨rfl,rfl⟩

end Selection
