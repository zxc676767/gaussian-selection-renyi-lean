import Run18ScaleOrbitResult
import Run18PhaseAllIndex

/-! Replace the radial inversion in every angular residual by the signed integral, including its derivatives on the open arc. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def scaletable18D (k l m : ℕ) (α h u : ℝ) :=
  orbit11Lift (scalesign18T (scaleorbit18E k l m α h u))

def scaletable18F (k l m : ℕ) (α h u : ℝ) :=
  u * (1-u) * rootarc18F k l m α (u,scaletable18D k l m α h u)

theorem scaletable18_d (ha : 1 < α) (hk : 0 < k) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hu : u ∈ Ioo (0:ℝ) 1) :
    scaletable18D k l m α h u = orbit11Direct k l m α h u :=
  (scaleorbit18_result ⟨hk,hm,hu.1,hu.2⟩ ha lo hi).2.2.2.1

theorem scaletable18_f (ha : 1 < α) (hk : 0 < k) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    EqOn (scaletable18F k l m α h) (phasechart18F k l m α h) (Ioo 0 1) := by
  intro t ht
  rw [scaletable18F,scaletable18_d ha hk hm lo hi ht]
  rfl

theorem scaletable18_layer (ha : 1 < α) (hk : 0 < k) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    phasecap18Count (scaletable18F k l m α h) = phasecap18Count (phasechart18F k l m α h) := by
  unfold phasecap18Count
  apply congrArg orbit11Lift
  apply orbit11_length_congr
  intro t _
  rw [phaseall18_layer (scaletable18_f ha hk hm lo hi)]

end Selection
