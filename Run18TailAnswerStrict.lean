import Run18TailTransferWinner

/-! The two limiting costs differ strictly as soon as there are
at least two tail coordinates. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {c : ℕ}

theorem tailans18_distinct (hc : 1 ≤ c) (hp : 0 < m)
    {v w : Fin (c+1) → ℝ} (hv : tailpass18Win false m v) (hw : tailpass18Win true m w) :
    shiftpair18Cost v < shiftpair18Cost w := by
  have hl : IsMinOn shiftpair18Cost (shiftpair18Set (c+1) m) v := hv.2
  have hu : IsMaxOn shiftpair18Cost (shiftpair18Set (c+1) m) w := hw.2
  by_contra! hh
  let j : Fin (c+1) := ⟨1,by omega⟩
  have hj : j ≠ 0 := by
    intro he
    have hz := congrArg Fin.val he
    exact (by decide : (1:ℕ) ≠ 0) hz
  let p := fill18Pad m ({0} : Finset (Fin (c+1)))
  have hz : p j = 0 := by simp [p,fill18Pad,hj]
  have ht : p 0 = m := by simp [p,fill18Pad]
  have hf : p ∈ shiftpair18Set (c+1) m := fill18_feasible hp (by simp)
  have ho : IsMaxOn shiftpair18Cost (shiftpair18Set (c+1) m) p := by
    apply isMaxOn_iff.mpr
    intro q hq
    exact (hu hq).trans (hh.trans (hl hf))
  have he : p j < p 0 := by rwa [hz,ht]
  have h := (shiftpair18_product hf ho hj he.le).2 he
  rw [hz,zero_mul] at h
  exact zero_ne_one h

end Selection
