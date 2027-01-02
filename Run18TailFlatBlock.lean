import Run18TailFlatLeader

/-! Deletion preserves the cardinality of every class distinct from the deleted value. -/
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

def tailflat18Block (p : Fin (n+1) → ℝ) (j : Fin (n+1)) (y : ℝ) :=
  massClass (fun k => p (j.succAbove k)) y

theorem tailflat18_card (hn : y ≠ p j) :
    (tailflat18Block p j y).card = (massClass p y).card := by
  apply Finset.card_bij (fun i _ => j.succAbove i)
  · exact fun i hi => mem_massClass.mpr ((mem_massClass (p:=fun k => p (j.succAbove k))).mp hi)
  · exact fun _ _ _ _ h => Fin.succAbove_right_injective h
  intro i hi
  have he : i ≠ j := fun e => hn ((mem_massClass.mp hi).symm.trans (congrArg p e))
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq he
  exact ⟨k,mem_massClass.mpr ((congrArg p hk).trans (mem_massClass.mp hi)),hk⟩

theorem tailflat18_other (ht : TwoMass p 1 l x y) (hx : p j = x)
    (k : Fin n) : p (j.succAbove k) = y ∨ p (j.succAbove k) = 0 := by
  refine (ht.2.2.2.2 _).resolve_left fun he => Fin.succAbove_ne j k ?_
  exact Finset.card_le_one.mp ht.2.2.1.le _ (mem_massClass.mpr he) _ (mem_massClass.mpr hx)

end Selection
