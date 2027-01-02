import Run18OrderBisTrace

/-! The answer from the threshold oracle is exact even when the search interval has been padded to a power of two. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p : ℕ → Prop} [DecidablePred p] {L M J K : ℕ}

theorem orderbis18_locate (hp : ∀ D, 0 < D → (p D ↔ D ≤ J)) (hm : J ≤ M)
    (hl : L ≤ J) (hu : J < L + 2^K) : (orderbis18Run p M K L).1 = J := by
  induction K generalizing L with
  | zero =>
    rw [orderbis18Run]
    simp only [pow_zero] at hu
    exact Nat.le_antisymm hl (Nat.le_of_lt_succ hu)
  | succ K ih =>
    rw [pow_succ] at hu
    rw [orderbis18Run]
    have h : 0 < (2:ℕ)^K := by positivity
    have he := hp (L + 2^K) (by omega)
    by_cases hd : L + 2^K ≤ M
    · by_cases hj : L + 2^K ≤ J
      · simp only [if_pos hd,if_pos (he.mpr hj)]
        exact ih hj (by omega)
      simp only [if_pos hd,if_neg (mt he.mp hj)]
      exact ih hl (by omega)
    simp only [if_neg hd]
    exact ih hl (by omega)

end Selection
