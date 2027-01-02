import Run18NewtonRowsGlobal
import Run18NewtonMomCount
import Run18SignRowsResult

/-! A row count using integral moments, Newton reconstruction and signatures. Neither a candidate root nor the optimum width is supplied as input. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def newtonrows18Count (upper : Bool) (n k l m : ℕ) (α h : ℝ) :=
  let μ := newtonrows18Global upper n α h
  let ν := newtonrows18Power upper n k l m α h
  newtonmom18Count ⌊μ 0⌋₊ ⌊ν 0⌋₊ μ ν

theorem newtonrows18_count (ha : 1 < α) (upper : Bool) (n k l m : ℕ) (h : ℝ) :
    newtonrows18Count upper n k l m α h = signrows18Count upper n k l m α h := by
  simp only [newtonrows18Count,newtonrows18_total ha,newtonrows18_size ha]
  exact newtonmom18_count _ _ (signrows18Score upper α h) _ _
    (fun j _ _ => newtonrows18_global ha upper n h j)
    (fun j _ _ => newtonrows18_power ha upper n k l m h j)

variable [NeZero n]

theorem newtonrows18_result (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hs : Orbit11Strip upper n k l m h) :
    newtonrows18Count upper n k l m α h = ((rootmoment18Angles α hs).card : ℝ) := by
  rw [newtonrows18_count ha,signrows18_result ha hh hs]

theorem newtonrows18_iff (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hs : Orbit11Strip upper n k l m h) :
    0 < newtonrows18Count upper n k l m α h ↔
      ∃ p : Fin n → ℝ, Orbit11Opt upper α h p ∧ Orbit11Pattern p k l m := by
  rw [newtonrows18_count ha,signrows18_iff ha hh hs]

end Selection
