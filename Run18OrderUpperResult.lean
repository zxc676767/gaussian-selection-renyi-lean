import Run18OrderUpperBound
import Run18OrderPathCross

/-! The upper threshold can be reached before a fixed excess order using an explicit dimension-independent bound on the original entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordupper18_result (hu : 0 < u) (hv : u ≤ v)
    (hd : ∀ w ∈ Ioc 0 v, 0 < centerlaw18D w)
    (hp : Law p) (he : entropy (1+u) p = h) (hh : h < ordupper18H v x)
    (hl : x < centerlaw18M u h) :
    ∃ w ∈ Ioo u v, centerlaw18M w (entropy (1+w) p) = x := by
  have hv' := hu.trans_le hv
  have hs := ordupper18_small hu hv' (hd v ⟨hv',le_rfl⟩) hp he hh
  rw [← ordpath18_eq hp hu he] at hl
  exact ordpath18_cross hp hu hv le_rfl hd hs hl

end Selection
