import Run18TailTransferClass

/-! The optimum value of the limiting problem is independent
of which optimizer is used at a transition. -/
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

def tailpass18Win (upper : Bool) (m : ℝ) (v : Fin n → ℝ) :=
  v ∈ shiftpair18Set n m ∧
    if upper then IsMaxOn shiftpair18Cost (shiftpair18Set n m) v
    else IsMinOn shiftpair18Cost (shiftpair18Set n m) v

theorem tailpass18_exists [NeZero n] (hp : 0 < m) (upper : Bool) :
    ∃ v : Fin n → ℝ, tailpass18Win upper m v := by
  cases upper
  · exact fill18_min hp
  exact (fill18_compact n m).exists_isMaxOn ⟨_,fill18_const hp⟩
    (fill18_continuous n).continuousOn

theorem tailpass18_same (hv : tailpass18Win upper m v) (hw : tailpass18Win upper m w) :
    shiftpair18Cost v = shiftpair18Cost w := by
  cases upper
  · have h1 : IsMinOn shiftpair18Cost (shiftpair18Set n m) v := hv.2
    have h2 : IsMinOn shiftpair18Cost (shiftpair18Set n m) w := hw.2
    exact le_antisymm (h1 hw.1) (h2 hv.1)
  have h1 : IsMaxOn shiftpair18Cost (shiftpair18Set n m) v := hv.2
  have h2 : IsMaxOn shiftpair18Cost (shiftpair18Set n m) w := hw.2
  exact le_antisymm (h2 hv.1) (h1 hw.1)

end Selection
