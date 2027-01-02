import Run18SignTaylorPoly
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-! A finite recurrence for the elementary symmetric functions. The argument n records how many simultaneous substitution steps have been taken. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {N : ℕ}

def newtonpoly18Step (μ v : ℕ → ℝ) (k : ℕ) :=
  if k = 0 then 1 else
    ((-1 : ℝ) ^ (k+1) * ∑ a ∈ Finset.antidiagonal k with a.1 < k,
      (-1 : ℝ)^a.1 * v a.1 * μ a.2) / k

def newtonpoly18Row (μ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | n+1 => newtonpoly18Step μ (newtonpoly18Row μ n)

def newtonpoly18P (N : ℕ) (μ : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (N+1), (-1)^j * (C (newtonpoly18Row μ N j) * X^(N-j))

theorem newtonpoly18_step {μ ν v w : ℕ → ℝ} {k : ℕ}
    (h₁ : ∀ j, 0 < j → j ≤ k → μ j = ν j)
    (h₂ : ∀ j, j < k → v j = w j) :
    newtonpoly18Step μ v k = newtonpoly18Step ν w k := by
  unfold newtonpoly18Step
  split
  · rfl
  congr 2
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨ha,hk⟩ := Finset.mem_filter.mp ha
  have he := Finset.mem_antidiagonal.mp ha
  rw [h₂ _ hk,h₁ a.2 (by omega) (by omega)]

end Selection
