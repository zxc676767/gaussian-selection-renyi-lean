import Run18TerminalTail

/-! Dimension reduction of the simultaneous single-level test on
every order range bounded away from one. No low-order assumption. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Terminal18Good (n : ℕ) (b : ℝ) : Prop :=
  (Jump18Reversal false (n+1) (1+b) ↔ 0 ≤ terminal18Delta n (1+b)) ∧
  (Jump18Reversal true (n+1) (1+b) ↔ 0 < terminal18Delta n (1+b))

def terminal18Bad (n : ℕ) := {a : ℝ | 0 < a ∧ ¬ Terminal18Good n a}

variable {a b : ℝ} {n : ℕ}

theorem terminal18_equal (hb : 0 < b) (ha : b ≤ a) (hn : terminal18Cap b ≤ n) :
    Terminal18Good n a ↔ Terminal18Good (terminal18Cap b) a := by
  have hp := terminal18_tail hb ha hn
  have hq := terminal18_tail hb ha (le_refl _)
  rw [Terminal18Good,Terminal18Good,terminal18_reverse false hb ha hn,
    terminal18_reverse true hb ha hn,iff_true_intro hp.le,iff_true_intro hp,
    iff_true_intro hq.le,iff_true_intro hq]

theorem terminal18_bad (hb : 0 < b) (hn : terminal18Cap b ≤ n) :
    terminal18Bad n ∩ Ici b = terminal18Bad (terminal18Cap b) ∩ Ici b := by
  ext a
  by_cases ha : b ≤ a
  · simp only [terminal18Bad,mem_inter_iff,mem_setOf_eq,terminal18_equal hb ha hn]
  simp [ha]

theorem terminal18_finite (hb : 0 < b) (ha : b ≤ a) :
    (∀ n ≥ 2, Terminal18Good n a) ↔
      ∀ n ∈ Finset.Icc 2 (terminal18Cap b), Terminal18Good n a := by
  refine ⟨fun h n hn => h n (Finset.mem_Icc.mp hn).1,?_⟩
  intro h n hn
  rcases le_total n (terminal18Cap b) with ht|ht
  · exact h n (Finset.mem_Icc.mpr ⟨hn,ht⟩)
  exact (terminal18_equal hb ha ht).mpr
    (h _ (Finset.mem_Icc.mpr ⟨le_trans (by norm_num) (terminal18_cap b),le_rfl⟩))

end Selection
