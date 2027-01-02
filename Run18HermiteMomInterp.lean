import Run18HermiteMomForm

/-! Lagrange interpolation on distinct real values, with zero padding to the specified number of coefficients. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f g : ℝ → ℝ} {N : ℕ} {D : Finset ℝ}

def hermitemom18Lift (D : Finset ℝ) (N : ℕ) : (D → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  LinearMap.pi fun i => (lcoeff ℝ i.val).comp
    (Lagrange.interpolate Finset.univ (fun x : D => (x : ℝ)))

theorem hermitemom18_interp (hN : D.card ≤ N) (w : D → ℝ) (x : D) :
    hermitemom18V (hermitemom18Lift D N w) x = w x := by
  let a : D → ℝ := fun z => (z : ℝ)
  have ha : Set.InjOn a (Finset.univ : Finset D) := fun _ _ _ _ h => Subtype.ext h
  let p := Lagrange.interpolate Finset.univ a w
  have hd : p.degree < (D.card : WithBot ℕ) := by
    simpa only [Finset.card_univ,Fintype.card_coe] using Lagrange.degree_interpolate_lt w ha
  have hp : p.natDegree < N := by
    by_cases he : p = 0
    · rw [he,natDegree_zero]
      exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨x.val,x.property⟩) hN
    rw [degree_eq_natDegree he] at hd
    exact lt_of_lt_of_le (by exact_mod_cast hd : p.natDegree < D.card) hN
  change (∑ i : Fin N, p.coeff i.val * (a x)^i.val) = w x
  rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i * (a x)^i),
      ← eval_eq_sum_range' hp]
  exact Lagrange.eval_interpolate_at_node w ha (Finset.mem_univ x)

end Selection
