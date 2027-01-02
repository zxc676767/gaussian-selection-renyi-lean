import Run18LowBandScore
import Run18LowBandStrip

/-! Closed-form score bounds using any certified interval for the log
odds. The leader and runner-up may lie on a proper support face. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j : Fin n} {a h x u : ℝ}

def lowband18Ratio (p v : Fin n → ℝ) (i j : Fin n) :=
  (v i-v j)*gaussianM p v (-v j)/log (p i/p j)

theorem PriceSolution.lowband18_interval (hs : PriceSolution a h p v) (ha : 1 < a)
    (hn : 3 ≤ n) (hj : 0 < p j) (hli : p j < p i)
    (ho : ∀ k, k ≠ i → p k ≤ p j)
    {K U : ℝ} (hk : 0 < K) (hb : log (p i/p j) ∈ Icc K U) :
    2-2*lowband18Loss (↑(n-1 : ℕ):ℝ) U/K ≤ lowband18Ratio p v i j ∧
      lowband18Ratio p v i j ≤ 2+2*(2+√(2*log (↑(n-1 : ℕ):ℝ)))/√K := by
  have hx := (sub_pos.mpr (hs.ordered ha hj hli)).le
  have hr : 1 ≤ (↑(n-1 : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n-1 by omega)
  have hg := hs.lowband18_gap ha hj hli
  have hl := Selection.lowband18_cost hr ((hk.le.trans hb.1).trans hb.2)
  have hu := hs.lowband18_score ha hn hj hli ho
  rw [add_assoc] at hu
  exact ⟨lowband18_lower hx (hs.lowband18_cost ha hn hj hli ho hb.2) hg.2 hl hk hb.1,
    lowband18_upper hx hg.1 hu (by positivity) hk hb.1⟩

end Selection
