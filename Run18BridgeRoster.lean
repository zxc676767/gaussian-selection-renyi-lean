import Run18BridgeRenyi
import Run18AllInputs

/-! Transfer the finite list, exact count, first complete depth and first
permanently complete depth to maximizing selection laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


def bridge18Winners (n : ℕ) (D a h : ℝ) :=
  {p : Fin n → ℝ | entropy a p = h ∧
    Bridge18Feasible D p (bridge18Scale D * orbit11Answer true n a h)}

def Bridge18Ready (n : ℕ) (D a h : ℝ) (j : ℕ) :=
  (↑(run18Solver n a h j) : Set (Fin n → ℝ)) = bridge18Winners n D a h

variable {n : ℕ} [NeZero n] {D a h : ℝ}

theorem bridge18_winners (hd : 0 < D) (ha : 1 < a) (hh : h ∈ Icc 0 (log n)) :
    bridge18Winners n D a h = {p | Orbit11Opt true a h p} :=
  Set.ext (bridge18_renyi hd ha hh).2

theorem bridge18_roster (hd : 0 < D) (ha : 1 < a) (hh : h ∈ Icc 0 (log n)) :
    (↑(run18FastList n a h) : Set (Fin n → ℝ)) = bridge18Winners n D a h ∧
    (bridge18Winners n D a h).Finite ∧
    (bridge18Winners n D a h).ncard = run18FastCount n a h ∧
    IsLeast {j | Bridge18Ready n D a h j} (run18FastDepth n a h).1 ∧
    IsLeast {j | ∀ i ≥ j, Bridge18Ready n D a h i} (run18FastDepth n a h).2 := by
  obtain ⟨hl,hc⟩ := run18_fast_roster (n := n) (h := h) ha
  have he := hl.trans (bridge18_winners hd ha hh).symm
  refine ⟨he, he ▸ (run18FastList n a h).finite_toSet, ?_, ?_⟩
  · rw [← he,Set.ncard_coe_Finset,hc]
  · simp only [Bridge18Ready, bridge18_winners hd ha hh]
    exact run18_fast_least ha

end Selection
