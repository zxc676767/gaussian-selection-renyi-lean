import Run18PhaseCapEncode
import Run18PhaseCapLayer

/-! A bounded nested integral recovers the exact zero count without integrating the kernel from the singular left endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

variable {j : ℕ} {y : ℝ}

def phasecap18Count (F : ℝ → ℝ) :=
  orbit11Lift (orbit11Length (fun t =>
    0 < orbit11Length (fun v => orbit11Lift t < phasecap18Tail F v)))

theorem phasecap18_result (hf : AnalyticOnNhd ℝ F (Ioc 0 1)) (hr : F 1 = 0)
    (hs : (rootdepth18Set F 0 1).Finite) :
    phasecap18Count F = ((rootdepth18Set F 0 1).ncard : ℝ) := by
  apply phasecap18_encode
  intro t ht
  exact phasecap18_test hf hr hs (div_pos ht.1 (sub_pos.mpr ht.2)).le

end Selection
