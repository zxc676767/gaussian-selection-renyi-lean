import Rank8Mean
import CompactFinish

noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h a T η : ℝ} {i j k : Fin n}

def rankN (x : ℝ) := sSup {j : ℕ | j = 0 ∨ 0 < j ∧ rankMean j ≤ x}

theorem rankN_bound (x : ℝ) :
    BddAbove {j : ℕ | j = 0 ∨ 0 < j ∧ rankMean j ≤ x} := by
  refine ⟨⌊x*√(2*π)*exp (x^2/2)⌋₊,?_⟩
  intro j hj
  rcases hj with rfl|⟨hj,hx⟩
  · exact Nat.zero_le _
  have hm : gaussianM (nearUniform j) 0 (-0) ≤ x := by simpa [rankMean] using hx
  have hs : (univ : Finset (Fin j)) ⊆ positiveSupport (nearUniform j) :=
    fun i _ => mem_positiveSupport.mpr (nearUniform_pos hj i)
  have hc := compact_label_bound (nearUniform_law hj) hm hs (by simp)
  apply Nat.le_floor
  simpa using hc

theorem rankN_exact (x : ℝ) :
    rankN x = 0 ∨ 0 < rankN x ∧ rankMean (rankN x) ≤ x := by
  exact Nat.sSup_mem (show {j : ℕ | j = 0 ∨ 0 < j ∧ rankMean j ≤ x}.Nonempty from
    ⟨0, Or.inl rfl⟩) (rankN_bound x)

theorem rankN_test {j : ℕ} {x : ℝ} (hj : 0 < j) (hx : rankMean j ≤ x) :
    j ≤ rankN x :=
  le_csSup (rankN_bound x) (show j = 0 ∨ 0 < j ∧ rankMean j ≤ x from Or.inr ⟨hj,hx⟩)

theorem rankN_size (hp : Law p) {s : Finset (Fin n)} (hs : s ⊆ positiveSupport p)
    (hv : ∀ i ∈ s, a ≤ v i) {x : ℝ} (hx : gaussianM p v (-a) ≤ x) :
    s.card ≤ rankN x := by
  rcases Nat.eq_zero_or_pos s.card with hz|hz
  · rw [hz]; exact Nat.zero_le _
  exact rankN_test hz ((rank_score hp hs hv hz).trans hx)

end Selection
