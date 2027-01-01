import Run18FloorOptimal

noncomputable section
open Real Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {t z : ℝ}

theorem floor18_support (hc : ∀ᶠ i in l, Floor18Case (b i) (h i) (p i))
    (hb : Tendsto b l (𝓝 0))
    (ht : Tendsto (fun i => floor18T (b i) (h i)) l (𝓝 t))
    (hv : Tendsto (fun i => floor18V (n i) (b i) (h i)) l (𝓝 z))
    (ht' : 0 < t) (hz : 0 < z) :
    Tendsto (fun i => floor18U (positiveSupport (p i)).card (b i)) l (𝓝 z) := by
  have hs := floor18_optimal hc hb ht hv ht' hz
  have hu := hs.add (floor18_mesh_limit hb)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs hu ?_ ?_
  · filter_upwards [hc] with i hi
    exact (floor18_mesh (lt_trans (by decide : 1 < 2) hi.dimension.2.1) hi.pos).2
  filter_upwards [hc] with i hi
  exact sub_le_iff_le_add.mp
    (floor18_mesh (lt_trans (by decide : 1 < 2) hi.dimension.2.1) hi.pos).1

theorem floor18_width (hc : ∀ᶠ i in l, Floor18Case (b i) (h i) (p i))
    (hb : Tendsto b l (𝓝 0))
    (ht : Tendsto (fun i => floor18T (b i) (h i)) l (𝓝 t))
    (hv : Tendsto (fun i => floor18V (n i) (b i) (h i)) l (𝓝 z))
    (ht' : 0 < t) (hz : 0 < z) :
    Tendsto (fun i => √(b i)*gaussianWidth (p i)) l (𝓝 (floor18A t*floor18F z)) := by
  have hs := floor18_optimal hc hb ht hv ht' hz
  have hw := floor18_trial hc hb hv
  have hl := ((floor18_coeff hb ht).mul (floor18_f_limit hz hs)).sub (floor18_small hb 5)
  have hu := ((floor18_a_limit ht).mul (floor18_f_limit hz hw)).add (floor18_small hb 5)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hc.mono fun _ hi => floor18_lower hi.pos hi.opt hi.dimension.2.1)
    (hc.mono fun _ hi => hi.step.2.2.1)

end Selection
