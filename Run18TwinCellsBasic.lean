import Run18TwinTiesResult
import Mathlib.Topology.Connected.TotallyDisconnected

/-! A finite exceptional set for the minimizing support, and the least minimizing size. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}
variable [NeZero n]

def twincells18E (n : ℕ) (α : ℝ) :=
  twinties18Set n α ∪ (fun i : ℕ => log i) '' (Finset.range (n+1) : Set ℕ)

def twincells18J (n : ℕ) (α h : ℝ) := sInf (Orbit11Supports false n α h)

theorem twincells18_finite (ha : 1 < α) : (twincells18E n α).Finite :=
  (twinties18_result ha).union ((Finset.range (n+1)).finite_toSet.image _)

theorem twincells18_nonempty (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    (Orbit11Supports false n α h).Nonempty := by
  obtain ⟨p,hp⟩ := orbit12_achieved (n:=n) false ha hh
  exact ⟨_,(orbit11_supports_iff ha).mpr ⟨p,hp,rfl⟩⟩

theorem twincells18_mem (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    twincells18J n α h ∈ Orbit11Supports false n α h :=
  Nat.sInf_mem (twincells18_nonempty ha hh)

omit [NeZero n] in
theorem twincells18_single (he : Orbit11Supports false n α h = {i}) :
    twincells18J n α h = i := by
  rw [twincells18J,he,csInf_singleton]

end Selection
