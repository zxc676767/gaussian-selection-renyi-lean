import Run18LowEndsMaximum
import Run18LowEndsMinimum

/-! Theorem 27. The two implications are sufficient tests. No statement
is made about the intervening region or the boundaries of the tests. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p q : Fin n → ℝ} {a h x y : ℝ}

theorem theorem27 [NeZero n] (hn : 3 ≤ n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2)) :
    (BandTest18Large n a h → Peak18Exact n a h ∧ LowEnds18Minimum n a h) ∧
    (BandTest18Small n a h → ∀ p : Fin n → ℝ, Orbit11Opt true a h p →
      ∃ x y z, Orbit11Levels p 1 1 (n-2) x y z) :=
  ⟨fun hg => ⟨lowends18_maximum hn ha hh hg,lowends18_minimum hn ha hh hg⟩,
    fun hg _ ho => (lowends18_max hn ha hh ho).2 hg⟩

end Selection
