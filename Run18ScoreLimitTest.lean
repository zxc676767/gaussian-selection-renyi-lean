import Run18ScoreLimitBound
import Run18ScoreLimitForce

/-! A verifiable one-sided test at the actual two largest probabilities excludes every third positive mass. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem PriceSolution.scorelim18_test (hs : PriceSolution (1+u) h p v)
    (hu : 0 < u) (hn : 3 ≤ n) (H : BandTest18Pair p (1+u) h i j)
    (hz : 0 < z) (hp : p j = exp (-z))
    (ht : scorelim18R n (v i-v j) ≤
      scorelim18T u (log (p i/p j)) - scorelim18P z)
    (hk : k ≠ i) (hl : 0 < p k) : p k = p j := by
  apply (H.rest k hk).eq_of_not_lt
  intro he
  have hb := hs.scorelim18_bound (lt_add_of_pos_right _ hu) hn H hz hp rfl
  have hf := hs.scorelim18_force hu H hl he
  linarith only [ht,hb,hf]

end Selection
