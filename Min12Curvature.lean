import Min12Rate
import Min12Edge

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {p c ξ : Fin n → ℝ} {i j k : Fin n}

theorem min12_mass_deriv (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (c ξ : Fin n → ℝ) :
    HasDerivAt (fun s => min12Mass p c ξ s i)
      ((ξ i-ξ j)*min12Edge (c i) (c j) (c k)+(ξ i-ξ k)*min12Edge (c i) (c k) (c j)) 0 := by
  have hh (s : ℝ) : min12Mass p c ξ s i =
      tri8Mass ((c i-c j)+(ξ i-ξ j)*s) ((c i-c k)+(ξ i-ξ k)*s) := by
    rw [min12Mass,pickMass_gaussianJ hi,tri8_mass hn hi hj hk hij hik hjk]
    unfold variationOffset
    congr 1 <;> ring
  simp only [hh,min12Edge]
  exact min12_edge_zero _ _ _ _

def min12Outer (i j : Fin n) (A B : ℝ) (l : Fin n) :=
  if l=i then A else if l=j then B else 0

theorem min12_rate_outer {r : Fin n → Fin n}
    (hr : Active p r) (hij : i ≠ j) (c : Fin n → ℝ) (A B t : ℝ) :
    let v := min12Outer i j A B
    HasDerivAt (variationB r c v) (min12Mass p c v t i*A+min12Mass p c v t j*B) t := by
  let v := min12Outer i j A B
  have he (l : Fin n) : min12Mass p c v t l*v l =
      (if l=i then min12Mass p c v t i*A else 0)+(if l=j then min12Mass p c v t j*B else 0) := by
    by_cases hi : l = i
    · subst l;simp [v,min12Outer,hij]
    by_cases hj : l = j
    · subst l;simp [v,min12Outer,hij.symm]
    simp [v,min12Outer,hi,hj]
  have h := min12_rate hr c v t
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
  exact h

theorem min12_hessian (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (c : Fin n → ℝ) (A B : ℝ) :
    let v := min12Outer i j A B
    HasDerivAt (fun t => min12Mass p c v t i*A+min12Mass p c v t j*B)
      (min12Edge (c i) (c j) (c k)*(A-B)^2+
       min12Edge (c i) (c k) (c j)*A^2+min12Edge (c j) (c k) (c i)*B^2) 0 := by
  let v := min12Outer i j A B
  have hd := ((min12_mass_deriv hn hi hj hk hij hik hjk c v).mul_const A).add
    ((min12_mass_deriv hn hj hi hk hij.symm hjk hik c v).mul_const B)
  convert hd using 1
  simp only [v,min12Outer,if_true,if_neg hij.symm,if_neg hik.symm,if_neg hjk.symm]
  rw [min12_edge_comm (c j) (c i)]
  ring

end Selection
