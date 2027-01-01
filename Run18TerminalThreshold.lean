import Run18TerminalFinite

/-! The maximal guaranteed initial interval of orders, clipped at C.
Using a sentinel avoids any convention about the infimum of no failures. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def terminal18Fails (C : ℝ) : Set ℝ :=
  {a | a = C ∨ 0 < a ∧ ∃ n ≥ 2, ¬ Terminal18Good n a}

def terminal18Local (C b : ℝ) : Set ℝ :=
  {a | a = C ∨ b ≤ a ∧ ∃ n ∈ Finset.Icc 2 (terminal18Cap b), ¬ Terminal18Good n a}

def terminal18Star (C : ℝ) := sInf (terminal18Fails C)
def terminal18Approx (C b : ℝ) := sInf (terminal18Local C b)

def Terminal18Safe (C t : ℝ) :=
  0 ≤ t ∧ t ≤ C ∧ ∀ a ∈ Ioo 0 t, ∀ n ≥ 2, Terminal18Good n a

variable {C b t : ℝ}

theorem terminal18_bdd (hC : 0 ≤ C) : BddBelow (terminal18Fails C) :=
  ⟨0,fun _ h => h.elim (fun h => hC.trans_eq h.symm) (fun h => h.1.le)⟩

theorem terminal18_le (hC : 0 ≤ C) :
    terminal18Star C ≤ C :=
  csInf_le (terminal18_bdd hC) (Or.inl rfl)

theorem terminal18_greatest (hC : 0 ≤ C) :
    IsGreatest {t | Terminal18Safe C t} (terminal18Star C) := by
  have he : (terminal18Fails C).Nonempty := ⟨C,Or.inl rfl⟩
  constructor
  · refine ⟨le_csInf he ?_,terminal18_le hC,?_⟩
    · rintro a (rfl|⟨ha,_⟩)
      · exact hC
      exact ha.le
    intro a ha n hn
    by_contra hx
    exact ha.2.not_le (csInf_le (terminal18_bdd hC) (Or.inr ⟨ha.1,n,hn,hx⟩))
  intro t ht
  apply le_csInf he
  rintro a (rfl|⟨hp,n,hn,hx⟩)
  · exact ht.2.1
  exact le_of_not_gt fun hh => hx (ht.2.2 a ⟨hp,hh⟩ n hn)

end Selection
