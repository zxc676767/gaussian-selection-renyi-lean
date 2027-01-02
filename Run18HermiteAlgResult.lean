import Run18HermiteAlgExpr
import Run18HermiteAlgSum
import Run18SignTiesResult

/-! The signature expansion counts all maximizing indices in a subfamily. The matrix size can be taken to be the subfamily cardinality. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f g : ℝ → ℝ} {N : ℕ} {D : Finset ℝ}

def hermitealg18Code (P : ℝ[X]) (M : ℕ) (Q : ℝ[X]) (K : ℕ) :=
  hermitealg18I P M * hermitealg18L Q K

def hermitealg18Answer (P : ℝ[X]) (M : ℕ) (Q : ℝ[X]) (K : ℕ)
    (F : ℝ[X] → Matrix (Fin N) (Fin N) ℝ) :=
  hermitealg18Sum (hermitealg18Code P M Q K) fun p => hermiteidx18Sig (F p)

theorem hermitealg18_answer (S T : Finset ι) (a : ι → ℝ) (hN : (T.image a).card ≤ N) :
    hermitealg18Answer (signtaylor18P S a) S.card (signtaylor18P T a) T.card
      (fun p => hermitemom18Mat T a (fun x => p.eval x) N) = signties18Sum S T a := by
  rw [hermitealg18Answer,hermitealg18_sig _ T a hN]
  simp only [hermitealg18Code,map_mul,hermitealg18_i,hermitealg18_l,signties18Sum]

open Classical in
theorem hermitealg18_result {T : Finset ι} (hT : T ⊆ S) (a : ι → ℝ) :
    hermitealg18Answer (signtaylor18P S a) S.card (signtaylor18P T a) T.card
      (fun p => hermitemom18Mat T a (fun x => p.eval x) T.card) =
      ((T.filter fun i => ∀ k ∈ S, a k ≤ a i).card : ℝ) := by
  rw [hermitealg18_answer _ _ _ Finset.card_image_le,signties18_result hT]

end Selection
