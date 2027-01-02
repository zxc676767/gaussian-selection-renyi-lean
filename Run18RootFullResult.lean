import Run18RootFullWin
import Run18RootSelectResult

/-! All labelled extrema by bounded multiplicity loops, direct integral counts, ranked angles and scalar comparisons. No angular root search occurs in the definition. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ}

open Classical in
def rootfull18Laws (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Fin n → ℝ) :=
  (rootfull18Win upper n α h).biUnion fun I =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun σ : Equiv.Perm (Fin n) =>
      orbit11Point α h I.u I.bound ∘ σ

theorem rootfull18_laws (ha : 1 < α) :
    rootfull18Laws upper n α h = rootselect18Laws upper n α h := by
  classical
  rw [rootfull18Laws,rootselect18Laws,rootfull18_win ha]
  refine Finset.biUnion_congr rfl ?_
  intro I hI
  simp only [rootselect18Index,Finset.mem_filter] at hI
  rw [(I.track ha ((roottable18_index ha I).mp hI.1)).1]

theorem rootfull18_result [NeZero n] (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    p ∈ rootfull18Laws upper n α h ↔ Orbit11Opt upper α h p := by
  rw [rootfull18_laws ha]
  exact rootselect18_result ha hh

end Selection
