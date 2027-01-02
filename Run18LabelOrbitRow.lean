import Run18RootFullResult
import Run18RootClassResult

/-! The labelled optimizers are partitioned into multiplicity rows. Distinct rows never share a labelled law. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ} [NeZero n]

open Classical in
def labelorbit18Row (upper : Bool) (n k l m : ℕ) (α h : ℝ) :=
  (rootfull18Laws upper n α h).filter fun p => Orbit11Pattern p k l m

theorem labelorbit18_mem (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    p ∈ labelorbit18Row upper n k l m α h ↔
      Orbit11Opt upper α h p ∧ Orbit11Pattern p k l m := by
  classical
  rw [labelorbit18Row,Finset.mem_filter,rootfull18_result ha hh]

omit [NeZero n] in
theorem labelorbit18_disjoint {r s t : ℕ} (hne : (k,l,m) ≠ (r,s,t)) :
    Disjoint (labelorbit18Row upper n k l m α h) (labelorbit18Row upper n r s t α h) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp hq
  rw [labelorbit18Row,Finset.mem_filter] at hp hq
  obtain ⟨rfl,rfl,rfl⟩ := hp.2.unique hq.2
  exact hne rfl

end Selection
