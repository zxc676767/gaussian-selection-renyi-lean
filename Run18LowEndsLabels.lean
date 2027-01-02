import TwoLevelBlocks
import Mathlib.Data.Fintype.Sigma

/-! An explicit parametrization of distinct ordered labels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p q : Fin n → ℝ} {a h x y : ℝ}

abbrev LowEnds18Labels (n : ℕ) := Σ i : Fin n, ↥(Finset.univ.erase i)

def lowends18Law (x y : ℝ) (s : LowEnds18Labels n) (r : Fin n) : ℝ :=
  if r = s.1 then x else if r = s.2.val then y else 0

theorem lowends18_card (n : ℕ) : Fintype.card (LowEnds18Labels n) = n*(n-1) := by
  unfold LowEnds18Labels
  rw [Fintype.card_sigma]
  simp

theorem lowends18_classes (hy : 0 < y) (hx : y < x) (s : LowEnds18Labels n) (r : Fin n) :
    (lowends18Law x y s r = x ↔ r = s.1) ∧
    (lowends18Law x y s r = y ↔ r = s.2.val) := by
  have hn := (Finset.mem_erase.mp s.2.property).1
  by_cases hr : r = s.1
  · subst r
    simp [lowends18Law,hx.ne',hn.symm]
  by_cases hs : r = s.2.val
  · simp [lowends18Law,hr,hs,hx.ne,hn]
  simp [lowends18Law,hr,hs,hy.ne,(hy.trans hx).ne]

theorem lowends18_model (hy : 0 < y) (hx : y < x) (s : LowEnds18Labels n) :
    TwoMass (lowends18Law x y s) 1 1 x y := by
  refine ⟨hy,hx,Finset.card_eq_one.mpr ⟨s.1,?_⟩,Finset.card_eq_one.mpr ⟨s.2.val,?_⟩,?_⟩
  · ext r
    rw [mem_massClass,Finset.mem_singleton,(lowends18_classes hy hx s r).1]
  · ext r
    rw [mem_massClass,Finset.mem_singleton,(lowends18_classes hy hx s r).2]
  intro r
  unfold lowends18Law
  split_ifs <;> simp

end Selection
