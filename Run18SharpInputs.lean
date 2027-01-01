import Run18SharpScreen
import Run18SharpTransfer
import Run18SharpSave

/-! Two explicit conditions for stopping simultaneously in all dimensions.
The bounds and the finite list of exceptional dimensions are independent
of the chosen sequence of entropies. -/
noncomputable section
open Real Set
namespace Selection

variable {A : ℕ → ℝ} {N : ℕ} {b C : ℝ}

def sharp18Limit (b : ℝ) : ℕ :=
  if 24/17 ≤ 1+b then 0 else if 1.23 ≤ 1+b then 3 else ⌊rankElementary (sharp18Radius b)⌋₊

theorem sharp18_orders (hb : 0 < b) (ha : ∀ n : ℕ, 0 < n → 1+b ≤ A n) :
    Sharp18Tail (sharp18Limit b) A := by
  have hs (n : ℕ) (hn : 0 < n) := (lt_add_of_pos_right 1 hb).trans_le (ha n hn)
  refine ⟨hs,?_⟩
  intro n inst hn u hu
  have hp := NeZero.pos n
  have h := ha n hp
  unfold sharp18Limit at hn
  split_ifs at hn with h1 h2
  · exact peak18_exact (hs n hp) hu (Or.inl (Or.inl (h1.trans h)))
  · exact peak18_exact (hs n hp) hu (Or.inr (Or.inr ⟨by omega,h2.trans h⟩))
  exact sharp18_joint_test (hs n hp)
    ((sharp18_decreasing hb (show b ≤ A n-1 by linarith only [h])).trans_lt
    (Nat.lt_of_floor_lt hn)) u hu

theorem sharp18_slow (hc : π/8 < C) (ha : ∀ n : ℕ, 0 < n → 1 < A n)
    (ht : ∀ n > N, C ≤ (A n-1)^2 * log n) :
    Sharp18Tail (max N (sharp18Cutoff C)) A := by
  refine ⟨ha,?_⟩
  intro n inst hn
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hn
  exact sharp18_explicit hc n h2 (ha n (NeZero.pos n)) (ht n h1)

end Selection
