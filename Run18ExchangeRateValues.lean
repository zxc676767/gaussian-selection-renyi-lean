import Run18BandTestChoose
import TwoLevelBlocks

/-! Identify the actual head and tail in an unordered two-block law. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q : Fin n → ℝ} {a b c d s r t u z w : ℝ}

theorem BandTest18Pair.exchangerate18_values {i j : Fin n} (H : BandTest18Pair p a b i j)
    (ht : TwoPattern p 1 m) : TwoMass p 1 m (p i) (p j) := by
  obtain ⟨x,y,h⟩ := ht
  have hi := ((h.2.2.2.2 i).imp_right fun he => he.resolve_right (H.pos.trans H.lt).ne')
  have hj := ((h.2.2.2.2 j).imp_right fun he => he.resolve_right H.pos.ne')
  rcases hi with h1|h1 <;> rcases hj with h2|h2
  · exact (H.lt.ne (h2.trans h1.symm)).elim
  · rw [h1,h2]
    exact h
  · exact (H.lt.not_le ((h1.trans_lt h.2.1).trans_eq h2.symm).le).elim
  exact (H.lt.ne (h2.trans h1.symm)).elim

end Selection
