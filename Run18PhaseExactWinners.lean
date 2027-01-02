import Run18PhaseExactIndex

/-! All labelled global optimizers via the uncut phase count, signed radial inversion and exact comparisons. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open Classical in
def phaseexact18Win (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  let C := phaseexact18Index upper n α h
  let f := scalewins18Value (n := n) α h
  C.filter fun I => if upper then ∀ J ∈ C, f J ≤ f I
                    else ∀ J ∈ C, f I ≤ f J

open Classical in
def phaseexact18Laws (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Fin n → ℝ) :=
  (phaseexact18Win upper n α h).biUnion fun I =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun σ : Equiv.Perm (Fin n) =>
      scalewins18Point α h I ∘ σ

theorem phaseexact18_laws (ha : 1 < α) :
    phaseexact18Laws upper n α h = scalewins18Laws upper n α h := by
  classical
  simp only [phaseexact18Laws,phaseexact18Win,phaseexact18_index ha,scalewins18Laws,scalewins18Win]

theorem phaseexact18_winners [NeZero n] {p : Fin n → ℝ} (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    p ∈ phaseexact18Laws upper n α h ↔ Orbit11Opt upper α h p := by
  rw [phaseexact18_laws ha]
  exact scalewins18_result ha hh

end Selection
