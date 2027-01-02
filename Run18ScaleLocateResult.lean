import Run18ScaleLocateCongr
import Run18ScaleCompactSlope

/-! The signed location integral uses the original open-chart expression and recovers the positive root. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q : ℝ → ℝ} {L t : ℝ}

open MeasureTheory

theorem scalelocate18_result (hp : ScaleSmooth18 p) (hl : Tendsto p atTop (𝓝 L))
    (h₀ : deriv p 0 = 0) (hd : ∀ x > 0, 0 < deriv p x) (hx : 0 < d) (hz : p d = 0) :
    let E := fun x => p (orbit11Lift x)
    IntervalIntegrable (scalesign18K E (scalesign18B E)) volume 0 1 ∧
      scalesign18T E = orbit11Unit d ∧ orbit11Lift (scalesign18T E) = d ∧
      HasDerivAt (scalesign18B E) 0 (orbit11Unit d) := by
  let E := fun x => p (orbit11Lift x)
  have hu := orbit11_unit hx
  obtain ⟨hf,hg,ht,_⟩ := scalecompact18_result hp hl
  have he : scalecompact18E p L (orbit11Unit d) = 0 := by
    rw [(scalelocate18_eq p L hu.2).eq_of_nhds,orbit11_lift hx,hz]
  obtain ⟨hi,hT,hB⟩ := scalesign18_result hu (E := scalecompact18E p L)
    (fun _ _ => ⟨hf.contDiffAt,hg.contDiffAt⟩) ((scalecompact18_zero hp hl).trans h₀)
    ht he (scalecompact18_pos hp hl hd hu).ne' (scalecompact18_mono hp hl hd)
  unfold scalesign18T at hT
  obtain ⟨hi',he'⟩ := rootmass18_congr zero_le_one (scalelocate18_kernel p L) ⟨hi,rfl⟩
  have hu' : scalesign18T E = orbit11Unit d := by
    unfold scalesign18T E
    rwa [he']
  exact ⟨hi',hu',(congrArg orbit11Lift hu').trans (orbit11_lift hx),hB.congr_of_eventuallyEq
    (scalelocate18_corr p L hu.2).symm⟩

end Selection
