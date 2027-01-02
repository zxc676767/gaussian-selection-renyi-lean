import Run18AngleTableIndex

/-! All labelled global optimizers via one ceiling for each three-level row, signed radial inversion and exact comparisons. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open Classical in
def angletable18Win (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  let C := angletable18Index upper n α h
  let f := scalewins18Value (n := n) α h
  C.filter fun I => if upper then ∀ J ∈ C, f J ≤ f I
                    else ∀ J ∈ C, f I ≤ f J

open Classical in
def angletable18Laws (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Fin n → ℝ) :=
  (angletable18Win upper n α h).biUnion fun I =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun σ : Equiv.Perm (Fin n) =>
      scalewins18Point α h I ∘ σ

theorem angletable18_laws (ha : 1 < α) :
    angletable18Laws upper n α h = scalewins18Laws upper n α h := by
  classical
  simp only [angletable18Laws,angletable18Win,angletable18_index ha,scalewins18Laws,scalewins18Win]

theorem angletable18_result [NeZero n] {p : Fin n → ℝ} (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    p ∈ angletable18Laws upper n α h ↔ Orbit11Opt upper α h p := by
  rw [angletable18_laws ha]
  exact scalewins18_result ha hh

end Selection
