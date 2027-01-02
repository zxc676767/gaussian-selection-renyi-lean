import Run18HermiteAlgMap
import Run18HermiteIdxResult

/-! The sum of a formal expression over distinct scores is a finite linear combination of signatures. The coefficients are the coefficients of the monoid algebra element. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f g : ℝ → ℝ} {N : ℕ} {D : Finset ℝ}

def hermitealg18Sum (C : HermiteAlg18) (F : ℝ[X] → ℝ) : ℝ :=
  C.sum fun p w => w * F p

theorem hermitealg18_sum (C : HermiteAlg18) (D : Finset ℝ) :
    hermitealg18Sum C (fun p => ∑ x ∈ D, Real.sign (p.eval x)) =
      ∑ x ∈ D, hermitealg18Eval x C := by
  simp only [hermitealg18Sum,hermitealg18Eval,MonoidAlgebra.lift_apply',Finsupp.sum,
    Algebra.id.map_eq_id,RingHom.id_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

theorem hermitealg18_sig (C : HermiteAlg18) (S : Finset ι) (a : ι → ℝ)
    (hN : (S.image a).card ≤ N) :
    hermitealg18Sum C (fun p =>
      hermiteidx18Sig (hermitemom18Mat S a (fun x => p.eval x) N)) =
      ∑ x ∈ S.image a, hermitealg18Eval x C := by
  simp_rw [hermiteidx18_result S a _ hN]
  exact hermitealg18_sum C _

end Selection
