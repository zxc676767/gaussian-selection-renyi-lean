import Run18WinningSystem
import GaussianCurvature

/-! Log concavity holds for the moving profiles on every actual orbit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem facelimit18_concave {n j m : ℕ} {d x a y z : ℝ} {p : Fin n → ℝ}
    (hp : Law p) (hl : Orbit11Levels p j 1 m a y z) (hx : 0 < x) :
    ConcaveOn ℝ univ (fun t => log (winning18J j m d x t)) := by
  have he : gaussianJ p (hl.block.offsets (d/x) x) = winning18J j m d x := by
    rw [hl.block.score hl.support]
    ext w
    rw [winning18_translate,div_mul_cancel₀ _ hx.ne']
  rw [← he]
  exact (gaussianJ_log_strictConcave hp _).concaveOn

end Selection
