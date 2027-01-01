import Run18Budget
import Run18Screen

/-! Uniform orders, slow approaches to one and a finite initial
exceptional range are all allowed. -/
noncomputable section
open Real Set
namespace Selection

variable {b C : ℝ} {A : ℕ → ℝ} {N : ℕ}

theorem run18_orders (hb : 0 < b) (ha : ∀ n : ℕ, 0 < n → 1+b ≤ A n) :
    Run18Orders (run18Limit b) A := by
  refine ⟨fun n hn => (lt_add_of_pos_right _ hb).trans_le (ha n hn),?_⟩
  intro n hn
  exact run18_tail_test hb (ha n (by omega)) hn

theorem run18_slow (hc : π/8 < C) (ha : ∀ n : ℕ, 0 < n → 1 < A n)
    (ht : ∀ n > N, C ≤ (A n-1)^2 * log n) :
    Run18Orders (max N (run18Cutoff C)) A := by
  refine ⟨ha,?_⟩
  intro n hn
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hn
  exact run18_screen hc (ha n (by omega)) h2 (ht n h1)

theorem run18_sequence {D : ℕ} (ha : Run18Orders D A) (H : ℕ → ℝ) :
    IsLeast {d : ℕ | 0 < d ∧ Run18Common A H d} (run18Together D A H) ∧
    IsLeast {d : ℕ | 0 < d ∧ ∀ j ≥ d, Run18Common A H j} (run18Uniform D A H) ∧
    IsLeast {K : ℕ | ∀ (n : ℕ) [NeZero n], (run18Maxima A H n).ncard ≤ n+K}
      (run18Excess D A H) ∧
    ∀ (n : ℕ) [NeZero n], (↑(run18Solver n (A n) (H n) (run18Together D A H)) :
      Set (Fin n → ℝ)) = run18Maxima A H n := by
  exact ⟨run18_together ha H,run18_uniform ha H,run18_excess ha H,
    fun n _ => (run18_common_list ha H n).1⟩

end Selection
