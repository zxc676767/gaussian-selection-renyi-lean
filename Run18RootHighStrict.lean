import Fill15Strict
import Orbit11Identify

/-! At every genuine three-group solution of the radial equation the objective strictly exceeds the global minimum. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem roothigh18_strict [NeZero n] (B : Orbit11Block n k l m)
    (ha : 1 < α) (hl : 0 < l) (H : Orbit11Shape k l m u)
    (hs : Orbit11Scale k l m α h u d) :
    orbit11Answer false n α h < gaussianWidth (B.ray u d) := by
  obtain ⟨hz,hy,hx⟩ := H.ordered hs.1
  have hc : (positiveMasses (B.ray u d)).card = 3 :=
    (B.levels H.left H.right hz hy hx).three hl
  exact gaussian15_strict ha (B.ray_law H.left u d) (B.ray_entropy H ha hs)
    (by rw [hc]; decide)

end Selection
