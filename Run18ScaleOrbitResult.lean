import Run18ScaleOrbitBase
import Run18ScaleLocateResult

/-! The signed integral in the open radial chart recovers each Gaussian scale directly from the entropy inequalities. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory

theorem scaleorbit18_at (H : Orbit11Shape k l m u) (ha : 1 < α)
    (hs : Orbit11Scale k l m α h u d) :
    let E := scaleorbit18E k l m α h u
    IntervalIntegrable (scalesign18K E (scalesign18B E)) volume 0 1 ∧
      scalesign18T E = orbit11Unit d ∧ orbit11Lift (scalesign18T E) = d ∧
      HasDerivAt (scalesign18B E) 0 (orbit11Unit d) :=
  scalelocate18_result (scaleorbit18_smooth H ha h) (scaleorbit18_limit H ha h)
    (scaleorbit18_zero H ha h) (fun _ hd => scaleorbit18_pos H ha h hd) hs.1 (sub_eq_zero.mpr hs.2)

theorem scaleorbit18_result (H : Orbit11Shape k l m u) (ha : 1 < α)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    let E := scaleorbit18E k l m α h u
    let T := scalesign18T E
    IntervalIntegrable (scalesign18K E (scalesign18B E)) volume 0 1 ∧ T ∈ Ioo (0:ℝ) 1 ∧
      orbit11Lift T = orbit11Radius k l m α h u ∧
      orbit11Lift T = orbit11Direct k l m α h u ∧
      Orbit11Scale k l m α h u (orbit11Lift T) ∧ HasDerivAt (scalesign18B E) 0 T := by
  have hs := H.scale ha lo hi
  obtain ⟨hi',he,hr,hb⟩ := scaleorbit18_at H ha hs
  dsimp only
  exact ⟨hi',he.symm ▸ orbit11_unit hs.1,hr,hr.trans (orbit11_direct_scale H ha hs).symm,
    hr.symm ▸ hs,he.symm ▸ hb⟩

end Selection
