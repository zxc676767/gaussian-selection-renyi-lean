import Run18PhaseAllIndex
import Run18RootFullResult

/-! All labelled optima using the phase table and retaining every maximizer and minimizer in a tie. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open Classical in
def phaseall18Win (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  let C := phaseall18Index upper n α h
  let f := rootfull18Value (n := n) α h
  C.filter fun I => if upper then ∀ J ∈ C, f J ≤ f I
                    else ∀ J ∈ C, f I ≤ f J

open Classical in
def phaseall18Laws (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Fin n → ℝ) :=
  (phaseall18Win upper n α h).biUnion fun I =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun σ : Equiv.Perm (Fin n) =>
      orbit11Point α h I.u I.bound ∘ σ

theorem phaseall18_laws (ha : 1 < α) :
    phaseall18Laws upper n α h = rootfull18Laws upper n α h := by
  classical
  simp only [phaseall18Laws,phaseall18Win,phaseall18_index ha,rootfull18Laws,rootfull18Win]

theorem phaseall18_result [NeZero n] {p : Fin n → ℝ} (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    p ∈ phaseall18Laws upper n α h ↔ Orbit11Opt upper α h p := by
  rw [phaseall18_laws ha]
  exact rootfull18_result ha hh

end Selection
