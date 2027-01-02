import Run18OrderPathContinuity

/-! A strict bracket at two orders yields an interior crossing for the same law. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordpath18_cross (hp : Law p) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ u)
    (hd : ∀ v ∈ Ioc 0 u, 0 < centerlaw18D v)
    (hl : ordpath18M p y < t) (hr : t < ordpath18M p x) :
    ∃ v ∈ Ioo x y, centerlaw18M v (entropy (1+v) p) = t := by
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' hxy (ordpath18_interval p hx hy hd)
    (show t ∈ Icc (ordpath18M p y) (ordpath18M p x) from ⟨hl.le,hr.le⟩)
  have hu := hx.trans_le hv.1
  rw [ordpath18_eq hp hu rfl] at he
  refine ⟨v,⟨?_,?_⟩,he⟩
  · apply lt_of_le_of_ne hv.1
    rintro rfl
    rw [ordpath18_eq hp hx rfl] at hr
    exact hr.ne he.symm
  apply lt_of_le_of_ne hv.2
  rintro rfl
  rw [ordpath18_eq hp hu rfl] at hl
  exact hl.ne he

end Selection
