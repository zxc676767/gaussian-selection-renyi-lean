import Run18NewtonPolyEval

/-! After n rounds the first n elementary symmetric functions are exact. The other input moments may be arbitrary. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {N : ℕ}

theorem newtonpoly18_row [Fintype ι] (f : ι → ℝ) (μ : ℕ → ℝ) (n k : ℕ)
    (hk : k ≤ n) (hp : ∀ j, 0 < j → j ≤ k → μ j = newtonpoly18Power f j) :
    newtonpoly18Row μ n k = newtonpoly18E f k := by
  induction n generalizing k with
  | zero =>
    have he : k = 0 := by omega
    rw [he,newtonpoly18Row,newtonpoly18_zero]
  | succ n ih =>
    rw [newtonpoly18Row,← newtonpoly18_eval f k]
    apply newtonpoly18_step hp
    exact fun j hj => ih j (by omega) (fun l hl hlj => hp l hl (hlj.trans hj.le))

theorem newtonpoly18_all [Fintype ι] (f : ι → ℝ) (μ : ℕ → ℝ)
    (hp : ∀ j, 0 < j → j ≤ Fintype.card ι → μ j = ∑ i, (f i)^j) :
    newtonpoly18P (Fintype.card ι) μ =
      ((Finset.univ : Finset ι).val.map fun i => X - C (f i)).prod := by
  let A := (Finset.univ : Finset ι).val.map f
  have he : A.card = Fintype.card ι := by simp [A]
  have ht := Multiset.prod_X_sub_X_eq_sum_esymm A
  rw [he] at ht
  refine Eq.trans ?_ (ht.symm.trans (by simp only [A,Multiset.map_map,Function.comp_def]))
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ Fintype.card ι := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [newtonpoly18_row f μ (Fintype.card ι) j hj' (fun r hr h => hp r hr (h.trans hj')),
    newtonpoly18E,MvPolynomial.aeval_esymm_eq_multiset_esymm,A]

end Selection
