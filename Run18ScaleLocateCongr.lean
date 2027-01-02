import Run18ScaleSignResult
import Run18ScaleCompactResult

/-! The signed kernel is unchanged on the open chart when the endpoint and the right ray are replaced by a constant. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q : ℝ → ℝ} {L t : ℝ}

theorem scalelocate18_eq (p : ℝ → ℝ) (L : ℝ) (ht : t < 1) :
    scalecompact18E p L =ᶠ[𝓝 t] fun x => p (orbit11Lift x) :=
  scaleglue18_left _ _ ht

theorem scalelocate18_corr (p : ℝ → ℝ) (L : ℝ) (ht : t < 1) :
    scalesign18B (scalecompact18E p L) =ᶠ[𝓝 t] scalesign18B (fun x => p (orbit11Lift x)) := by
  have he := scalelocate18_eq p L ht
  filter_upwards [he,he.deriv] with x h₁ h₂
  unfold scalesign18B
  rw [h₁,h₂]

theorem scalelocate18_kernel (p : ℝ → ℝ) (L : ℝ) :
    EqOn (scalesign18K (scalecompact18E p L) (scalesign18B (scalecompact18E p L)))
      (scalesign18K (fun x => p (orbit11Lift x)) (scalesign18B (fun x => p (orbit11Lift x))))
      (Ioo 0 1) := by
  intro t ht
  unfold scalesign18K
  rw [(scalelocate18_eq p L ht.2).eq_of_nhds, (scalelocate18_corr p L ht.2).deriv_eq]

end Selection
