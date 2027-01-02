import Run18HermiteAlgMap
import Run18SignMultResult

/-! The finite algebraic expansion of the two sign expressions is independent of the evaluation point. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f g : ℝ → ℝ} {N : ℕ} {D : Finset ℝ}

def hermitealg18D (p : ℝ[X]) (j : ℕ) : HermiteAlg18 :=
  hermitealg18Atom ((derivative^[j]) p)

def hermitealg18Bit (u : HermiteAlg18) : HermiteAlg18 :=
  1 + (1/2 : ℝ) • u - (1/2 : ℝ) • u^2

def hermitealg18I (p : ℝ[X]) (M : ℕ) : HermiteAlg18 :=
  ∏ j ∈ Finset.range M, hermitealg18Bit (hermitealg18D p (j+1))

def hermitealg18L (p : ℝ[X]) (N : ℕ) : HermiteAlg18 :=
  ∑ j ∈ Finset.range N, ∏ k ∈ Finset.range j, (1 - (hermitealg18D p (k+1))^2)

theorem hermitealg18_bit (z : ℝ) (u : HermiteAlg18) :
    hermitealg18Eval z (hermitealg18Bit u) =
      1 + hermitealg18Eval z u / 2 - (hermitealg18Eval z u)^2 / 2 := by
  rw [hermitealg18Bit,map_sub,map_add,map_one,map_smul,map_smul,map_pow,
    smul_eq_mul,smul_eq_mul]
  ring

theorem hermitealg18_i (z : ℝ) (p : ℝ[X]) (M : ℕ) :
    hermitealg18Eval z (hermitealg18I p M) = signindicator18I p M z := by
  simp only [hermitealg18I,map_prod,hermitealg18_bit,hermitealg18D,hermitealg18_atom,
    signindicator18I,signindicator18Bit,signindicator18D]

theorem hermitealg18_l (z : ℝ) (p : ℝ[X]) (N : ℕ) :
    hermitealg18Eval z (hermitealg18L p N) = signmult18L p N z := by
  simp only [hermitealg18L,map_sum,map_prod,map_sub,map_one,map_pow,hermitealg18D,
    hermitealg18_atom,signmult18L,signmult18Term,signindicator18D]

end Selection
