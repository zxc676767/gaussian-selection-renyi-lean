import Run18FloorStep
import Run18FloorRate
import Run18FloorLocate
import Run18FloorClip

/-! Localization for arbitrary sequences or nets. Convergence of the
clipped target suffices, even if the ambient dimension scale oscillates. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {t z : ℝ}

theorem floor18_trial (hc : ∀ᶠ i in l, Floor18Case (b i) (h i) (p i))
    (hb : Tendsto b l (𝓝 0))
    (hv : Tendsto (fun i => floor18V (n i) (b i) (h i)) l (𝓝 z)) :
    Tendsto (fun i => floor18W (n i) (b i) (h i)) l (𝓝 z) := by
  have ht := hv.sub (floor18_mesh_limit hb)
  rw [sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hv
    (hc.mono fun _ hi => hi.step.1) (hc.mono fun _ hi => hi.step.2.1)

theorem floor18_optimal (hc : ∀ᶠ i in l, Floor18Case (b i) (h i) (p i))
    (hb : Tendsto b l (𝓝 0))
    (ht : Tendsto (fun i => floor18T (b i) (h i)) l (𝓝 t))
    (hv : Tendsto (fun i => floor18V (n i) (b i) (h i)) l (𝓝 z))
    (ht' : 0 < t) (hz : 0 < z) :
    Tendsto (fun i => floor18S (p i) (b i)) l (𝓝 z) := by
  have hw := floor18_trial hc hb hv
  have hu := ((floor18_a_limit ht).mul (floor18_f_limit hz hw)).add (floor18_small hb 10)
  rw [add_zero] at hu
  refine floor18_locate hz hv (floor18_mesh_limit hb) ?_
    (floor18_strict (floor18_coeff hb ht) hu (floor18_a_pos ht') ?_)
  · exact hc.mono fun _ hi => ⟨hi.location.1,hi.clip⟩
  exact hc.mono fun _ hi => hi.step.2.2.2

end Selection
