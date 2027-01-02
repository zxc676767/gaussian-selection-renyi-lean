import Run18OrderHitResult

/-! The actual finite minimum over ordered pairs. The value one stands for a false zero test when there are no admissible pairs. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r D : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]
variable {p : ℝ × ℝ} {z : ℕ × ℕ}
open scoped Classical

def ordermin18Pairs (n : ℕ) (E : Set (ℕ × ℕ)) :=
  (orderhit18_pairs n E).toFinset

def ordermin18G (n : ℕ) (x y : ℝ) (z : ℕ × ℕ) (p : ℝ × ℝ) :=
  orderarea18I n z.1 p.2 x p.1 + orderarea18I n z.2 p.2 p.1 y

def ordermin18F (n : ℕ) (E : Set (ℕ × ℕ)) (x y : ℝ) (p : ℝ × ℝ) :=
  if e : (ordermin18Pairs n E).Nonempty then
    ordersides18P x y p.1 + (ordermin18Pairs n E).inf' e (fun z => ordermin18G n x y z p)
  else 1

omit [NeZero n] in
theorem ordermin18_mem : z ∈ ordermin18Pairs n E ↔ z ∈ orderhit18Pairs n E :=
  Set.Finite.mem_toFinset _

omit [NeZero n] in
theorem ordermin18_pair (he : (ordermin18Pairs n E).Nonempty) (x y : ℝ) (p : ℝ × ℝ) :
    ∃ z ∈ orderhit18Pairs n E,
      ordermin18F n E x y p = orderhit18W n z.1 z.2 x y p.1 p.2 ∧
      ∀ w ∈ orderhit18Pairs n E, ordermin18F n E x y p ≤ orderhit18W n w.1 w.2 x y p.1 p.2 := by
  let f := fun z => ordermin18G n x y z p
  obtain ⟨z,hz,ht⟩ := Finset.exists_mem_eq_inf' he f
  rw [ordermin18F,dif_pos he]
  refine ⟨z,ordermin18_mem.mp hz,congrArg (ordersides18P x y p.1 + ·) ht,?_⟩
  exact fun w hw => add_le_add le_rfl (Finset.inf'_le f (ordermin18_mem.mpr hw))

end Selection
