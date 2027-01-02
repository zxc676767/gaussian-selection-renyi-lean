import Run18ThreeLevelLocal
import Run18ThreeLevelCompact

/-! The width is strictly quasiconcave as a function of the largest probability on the ordered ternary entropy level. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q r : Fin 3 → ℝ} {x y z : ℝ}

theorem threelevel18_strict (ha : 1 < α) (hp : ThreeLevel18 α h p)
    (hq : ThreeLevel18 α h q) (hr : ThreeLevel18 α h r)
    (hu : p 0 < r 0) (hv : r 0 < q 0) :
    min (gaussianWidth p) (gaussianWidth q) < gaussianWidth r := by
  obtain ⟨t,⟨ht,ht'⟩,hm⟩ := threelevel18_minimum ha hp (hu.trans hv).le
  have he (z : Fin 3 → ℝ) (hz : ThreeLevel18 α h z) (hz' : z 0 ∈ Ioo (p 0) (q 0)) :
      gaussianWidth t < gaussianWidth z := by
    obtain ⟨s,hs,hs',hsz⟩ := threelevel18_open ha hp hq hz hz'.1 hz'.2
    exact (isMinOn_iff.mp hm s ⟨hs,hs'.1.le,hs'.2.le⟩).trans_lt hsz
  have hle : min (gaussianWidth p) (gaussianWidth q) ≤ gaussianWidth t := by
    rcases ht'.1.eq_or_lt with h₀|h₀
    · rw [← hp.inject ht ha h₀]
      exact min_le_left _ _
    rcases ht'.2.eq_or_lt with h₁|h₁
    · rw [ht.inject hq ha h₁]
      exact min_le_right _ _
    exact (lt_irrefl _ (he t ht ⟨h₀,h₁⟩)).elim
  exact hle.trans_lt (he r hr ⟨hu,hv⟩)

end Selection
