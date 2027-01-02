import Run18Labels
import TwoLevelBlocks

/-! Labelled placements of the two positive mass classes, with no choice of an order on the zero coordinates. -/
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

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

def tailreg18Law (x y : ℝ) (s : Run18Labels n d l) (i : Fin n) :=
  if i ∈ s.1.val then x else if i ∈ s.2.val then y else 0

theorem tailreg18_first (hy : 0 < y) (hx : y < x) (s : Run18Labels n d l) :
    massClass (tailreg18Law x y s) x = s.1.val := by
  ext i
  rw [mem_massClass,tailreg18Law]
  by_cases hi : i ∈ s.1.val
  · rw [if_pos hi]
    exact iff_of_true rfl hi
  rw [if_neg hi]
  exact iff_of_false (by split_ifs <;> first | exact hx.ne | exact (hy.trans hx).ne) hi

theorem tailreg18_second (hy : 0 < y) (hx : y < x) (s : Run18Labels n d l) :
    massClass (tailreg18Law x y s) y = s.2.val := by
  ext i
  rw [mem_massClass,tailreg18Law]
  by_cases hi : i ∈ s.2.val
  · have hn := Finset.mem_compl.mp ((Finset.mem_powersetCard.mp s.2.property).1 hi)
    rw [if_neg hn,if_pos hi]
    exact iff_of_true rfl hi
  rw [if_neg hi]
  exact iff_of_false (by split_ifs <;> first | exact hx.ne' | exact hy.ne) hi

theorem tailreg18_model (hy : 0 < y) (hx : y < x) (s : Run18Labels n d l) :
    TwoMass (tailreg18Law x y s) d l x y := by
  refine ⟨hy,hx,?_,?_,?_⟩
  · rw [tailreg18_first hy hx,s.1.property]
  · rw [tailreg18_second hy hx,(Finset.mem_powersetCard.mp s.2.property).2]
  intro i
  unfold tailreg18Law
  split_ifs <;> simp

end Selection
