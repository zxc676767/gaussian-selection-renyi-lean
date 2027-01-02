import Run18TailFlatResult

/-! The explicit integer rule is locally constant away from the finite set of transitions. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

theorem tailreg18_stable [NeZero n] (hp : 0 < m) (hx : tailflat18Off n m)
    (hg : Tendsto g F (𝓝 m)) :
    ∀ᶠ i in F, rung18Index n (g i) = rung18Index n m := by
  have hb : ∀ᶠ i in F, ∀ k : Fin n, 0 < k.val →
      (g i ≤ rung18Next k.val ↔ m ≤ rung18Next k.val) := by
    apply eventually_all.mpr
    intro k
    by_cases hk : 0 < k.val
    · rcases lt_or_gt_of_ne (hx k.val hk k.isLt) with h|h
      · filter_upwards [hg.eventually (gt_mem_nhds h)] with i hi
        exact fun _ => iff_of_true (le_of_lt hi) h.le
      filter_upwards [hg.eventually (lt_mem_nhds h)] with i hi
      exact fun _ => iff_of_false (not_le.mpr hi) h.not_le
    exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [hg.eventually (lt_mem_nhds hp),hb] with i hi hk
  change 0 < g i at hi
  have h1 := (rung18_first (NeZero.pos n) hi).1
  have h2 := (rung18_first (NeZero.pos n) hp).1
  rcases lt_trichotomy (rung18Index n (g i)) (rung18Index n m) with he|he|he
  · have ht := he.trans_le h2.2
    exact (he.not_le ((rung18_index_le hp ht).mpr
      ((hk ⟨_,ht⟩ h1.1).mp ((rung18_index_le hi ht).mp le_rfl)))).elim
  · exact he
  have ht := he.trans_le h1.2
  exact (he.not_le ((rung18_index_le hi ht).mpr
    ((hk ⟨_,ht⟩ h2.1).mpr ((rung18_index_le hp ht).mp le_rfl)))).elim

end Selection
