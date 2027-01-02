import Rank8Global
import Orbit11Station

/-! A three-level stationary law gives equality of the two secant slopes. Neither local optimality nor any multiplicity condition is needed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem PriceSolution.rootbox18_cut [NeZero n] {p v : Fin n → ℝ} {i j t : Fin n}
    (hs : PriceSolution α h p v) (ha : 1 < α)
    (ht : 0 < p t) (htj : p t < p j) (hji : p j < p i) :
    gaussianM p v (-v j) < rankR (α-1) ∧ gaussianM p v (-v t) < rankU (α-1) := by
  obtain ⟨T,η,hf⟩ := hs.affine ha
  apply hs.rank_cut ha ht htj.le hji.le (htj.trans hji)
  rw [hs.rank_slope ha hf ht htj,hs.rank_slope ha hf (ht.trans htj) hji]

end Selection
