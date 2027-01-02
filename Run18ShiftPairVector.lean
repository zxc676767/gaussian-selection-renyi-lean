import Run18ShiftPairDerivative

/-! Embed the comparison in a finite simplex of arbitrary mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d : ℕ} {p : Fin d → ℝ} {i j : Fin d} {m t : ℝ}

def shiftpair18Set (d : ℕ) (m : ℝ) : Set (Fin d → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = m}

def shiftpair18Cost (p : Fin d → ℝ) := ∑ i, shiftpair18F (p i)

def shiftpair18Move (p : Fin d → ℝ) (i j : Fin d) (t : ℝ) (k : Fin d) :=
  if k = i then p i+t else if k = j then p j-t else p k

theorem shiftpair18_sum (h : i ≠ j) (f : ℝ → ℝ) (t : ℝ) :
    ∑ k, f (shiftpair18Move p i j t k) =
      ∑ k, f (p k) + (f (p i+t)-f (p i)) + (f (p j-t)-f (p j)) := by
  have he (k : Fin d) : f (shiftpair18Move p i j t k) =
      f (p k)+(if k = i then f (p i+t)-f (p i) else 0)+
        (if k = j then f (p j-t)-f (p j) else 0) := by
    by_cases hi : k = i
    · subst k
      simp [shiftpair18Move,h]
    by_cases hj : k = j
    · subst k
      simp [shiftpair18Move,hi]
    simp [shiftpair18Move,hi,hj]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem shiftpair18_feasible (hp : p ∈ shiftpair18Set d m) (h : i ≠ j)
    (hi : 0 ≤ p i+t) (hj : 0 ≤ p j-t) : shiftpair18Move p i j t ∈ shiftpair18Set d m := by
  constructor
  · intro k
    unfold shiftpair18Move
    split_ifs
    · exact hi
    · exact hj
    exact hp.1 k
  have he := shiftpair18_sum (p := p) h (fun x => x) t
  rw [he,hp.2]
  ring

theorem shiftpair18_change (p : Fin d → ℝ) (h : i ≠ j) (t : ℝ) :
    shiftpair18Cost (shiftpair18Move p i j t)-shiftpair18Cost p =
      shiftpair18G (p i) (p j) t-shiftpair18G (p i) (p j) 0 := by
  rw [shiftpair18Cost,shiftpair18Cost,shiftpair18_sum h,shiftpair18G,shiftpair18G,add_zero,sub_zero]
  ring

end Selection
