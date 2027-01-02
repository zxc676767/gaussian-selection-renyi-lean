import Run18RootSelectOrbit

/-! Enumerate the complete labelled maximizing or minimizing set. Taking a finite union removes repetitions caused by symmetries. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ}

open Classical in
def rootselect18Laws (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Fin n → ℝ) :=
  (rootselect18Index upper n α h).biUnion fun I =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun σ : Equiv.Perm (Fin n) => I.law α h ∘ σ

theorem rootselect18_result [NeZero n] (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    p ∈ rootselect18Laws upper n α h ↔ Orbit11Opt upper α h p := by
  classical
  rw [rootselect18_orbit ha hh]
  simp only [rootselect18Laws,Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,
    true_and,eq_comm]

theorem rootselect18_finite [NeZero n] (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (upper : Bool) : {p : Fin n → ℝ | Orbit11Opt upper α h p}.Finite :=
  (rootselect18Laws upper n α h).finite_toSet.subset fun _ hp =>
    (rootselect18_result ha hh).mpr hp

end Selection
