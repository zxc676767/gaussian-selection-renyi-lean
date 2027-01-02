import Run18PhaseCapStop

/-! An inner superlevel length for a real threshold is exactly the integral that extracts a ranked zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

variable {j : ℕ} {y : ℝ}

def phasecap18Tail (F : ℝ → ℝ) (x : ℝ) :=
  phaserank18C F x - phasearc18Start F x - 1/2

theorem phasecap18_tail (hf : AnalyticOnNhd ℝ F (Ioc 0 1)) (hr : F 1 = 0)
    (hs : (rootdepth18Set F 0 1).Finite) (hx : x ∈ Ioo (0:ℝ) 1) :
    phasecap18Tail F x = ((rootdepth18Set F x 1).ncard : ℝ) := by
  rw [phasecap18Tail,phaserank18_tail hf hr hs hx]
  ring

theorem phasecap18_layer (hf : AnalyticOnNhd ℝ F (Ioc 0 1)) (hr : F 1 = 0)
    (hs : (rootdepth18Set F 0 1).Finite) (hx : 0 ≤ x) :
    orbit11Length (fun v => x < phasecap18Tail F v) = phaserank18At F (⌊x⌋₊+1) := by
  apply orbit11_length_congr
  intro v hv
  rw [phasecap18_tail hf hr hs hv,phaserank18_cut hf hr hs hv]
  exact (Nat.floor_lt hx).symm

theorem phasecap18_test (hf : AnalyticOnNhd ℝ F (Ioc 0 1)) (hr : F 1 = 0)
    (hs : (rootdepth18Set F 0 1).Finite) (hx : 0 ≤ x) :
    0 < orbit11Length (fun v => x < phasecap18Tail F v) ↔
      x < ((rootdepth18Set F 0 1).ncard : ℝ) := by
  rw [phasecap18_layer hf hr hs hx,phasecap18_pos hf hr hs,Nat.floor_lt hx]

end Selection
