import Run18HermiteMomForm

/-! A linear injection from a coordinate space to the values on the larger node set, padded by zeros. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f g : ℝ → ℝ} {N : ℕ} {D : Finset ℝ}

def hermiteidx18Enum (B : Finset ℝ) : B ≃ Fin B.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe B)

def hermiteidx18Pad (D B : Finset ℝ) : (Fin B.card → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun w x := if h : x.val ∈ B then w (hermiteidx18Enum B ⟨x.val,h⟩) else 0
  map_add' v w := by
    ext x
    by_cases h : x.val ∈ B <;> simp [h]
  map_smul' c v := by
    ext x
    by_cases h : x.val ∈ B <;> simp [h]

theorem hermiteidx18_zero {B : Finset ℝ} (w : Fin B.card → ℝ) (x : D)
    (hx : x.val ∉ B) : hermiteidx18Pad D B w x = 0 := by
  simp [hermiteidx18Pad,hx]

theorem hermiteidx18_witness {B : Finset ℝ} (hb : B ⊆ D)
    {w : Fin B.card → ℝ} (hw : w ≠ 0) :
    ∃ x : D, x.val ∈ B ∧ hermiteidx18Pad D B w x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  obtain ⟨x,rfl⟩ := (hermiteidx18Enum B).surjective i
  refine ⟨⟨x.val,hb x.property⟩,x.property,?_⟩
  simpa [hermiteidx18Pad,x.property] using hi

end Selection
