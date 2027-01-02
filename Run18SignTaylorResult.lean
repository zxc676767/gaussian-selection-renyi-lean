import Run18SignTaylorNonneg
import Run18SignTaylorPositive

/-! At a listed value, checking the positive-degree Taylor coefficients through the number of indices is necessary and sufficient for being largest. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f : ι → ℝ} {z : ℝ}

theorem signtaylor18_result {i : ι} (hi : i ∈ S) (f : ι → ℝ) :
    (∀ j ∈ Finset.range S.card, 0 ≤ (taylor (f i) (signtaylor18P S f)).coeff (j+1)) ↔
      ∀ k ∈ S, f k ≤ f i :=
  ⟨signtaylor18_le (signtaylor18_zero hi f),fun h j _ => signtaylor18_nonneg h (j+1)⟩

end Selection
