import WinningStrip

/-! A union of N disjoint boxes of probability at least C/N². -/
noncomputable section
open Set MeasureTheory
namespace Selection
variable {n : ℕ} {i j : Fin n} {p c : Fin n → ℝ}

theorem grid_step {N : ℕ} (m : Fin (N+1)) :
    (m.val:ℝ) * (1 / ((N:ℝ)+1)) + 1 / ((N:ℝ)+1) ≤ 1 := by
  have hm : (m.val:ℝ) + 1 ≤ (N:ℝ)+1 := by exact_mod_cast m.isLt
  rw [← add_one_mul, mul_one_div, div_le_iff₀ (by positivity : 0 < (N:ℝ)+1), one_mul]
  exact hm

theorem grid_disjoint {t : ℝ} (ht : 0 < t) {a b : ℕ} (hab : a < b) :
    Disjoint (stripBox c i j (a*t) t) (stripBox c i j (b*t) t) := by
  apply disjoint_left.mpr
  intro x ha hb
  have h : (a:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast hab
  linarith [(strip_i ha).2, (strip_i hb).1, mul_le_mul_of_nonneg_right h ht.le]

variable [NeZero n]

theorem near_winner (c : Fin n → ℝ) (hi : 0 < p i) (hij : i ≠ j) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ,
      let t := 1 / ((N:ℝ)+1)
      ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧ 2*(K*t) ≤ (gaussianSpace n S).toReal ∧
        ∀ x ∈ S, rule p (fun l (y : Fin n → ℝ) => y l) c x = i ∧
          -(max (c j - c i) 0 + t) ≤ x j - x i := by
  obtain ⟨C, hC, h⟩ := strip_probability c hij
  refine ⟨C/2, half_pos hC, ?_⟩
  intro N t
  have ht : 0 < t := by dsimp [t]; positivity
  let f := fun m : Fin (N+1) => stripBox c i j (m.val*t) t
  have hm (m) : MeasurableSet (f m) := strip_measurable _ _ _ _ _
  have hd : (↑(Finset.univ : Finset (Fin (N+1))) : Set _).PairwiseDisjoint f := by
    intro a _ b _ hab
    rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun h => hab (Fin.ext h)) with hlt|hlt
    · exact grid_disjoint ht hlt
    exact (grid_disjoint ht hlt).symm
  refine ⟨⋃ m ∈ Finset.univ, f m, MeasurableSet.biUnion (Set.to_countable _)
    (fun m _ => hm m), ?_, ?_⟩
  · rw [measure_biUnion_finset hd (fun m _ => hm m),
      ENNReal.toReal_sum (fun m _ => measure_ne_top _ _)]
    have hb : ∀ m, C*t^2 ≤ (gaussianSpace n (f m)).toReal :=
      fun m => h _ _ (by positivity) ht (grid_step m)
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (fun m _ => hb m))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    dsimp only [t]
    field_simp
    ring
  · intro x hx
    obtain ⟨m, hm'⟩ := mem_iUnion.mp hx
    obtain ⟨_, hx'⟩ := mem_iUnion.mp hm'
    exact strip_winner hi hij (u := m.val*t) (by positivity) hx'

end Selection
