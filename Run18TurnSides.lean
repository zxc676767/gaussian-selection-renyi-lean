import Run18TurnProduct

/-! Each Gaussian block separately satisfies the derivative
condition for the Gibbs identity, with the other block frozen. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m r n : ℕ} (A : Fin n → Fin m → ℝ) (B : Fin n → Fin r → ℝ)
  (d : Fin n → ℝ) (t : ℝ)

def turn18Y := turn18Path (turn18Left r A) (turn18Right m B) d t

theorem turn18_Y : Continuous (turn18Y A B d t) := turn18_cont A B d t

theorem turn18_fst (y : Fin r → ℝ) :
    Gibbs18Slices (fun x => turn18Y A B d t (x,y)) A (cos t) := by
  intro z l i
  exact ((((gibbs18_coord A z l i).const_mul (cos t)).add_const
    (sin t*gibbs18Lin B y i)).add_const (d i))

theorem turn18_snd (x : Fin m → ℝ) :
    Gibbs18Slices (fun y => turn18Y A B d t (x,y)) B (sin t) := by
  intro z l i
  exact ((((gibbs18_coord B z l i).const_mul (sin t)).const_add
    (cos t*gibbs18Lin A x i)).add_const (d i))

end Selection
