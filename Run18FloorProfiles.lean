import Run18FloorResult

/-! The finite and infinite dimension scales of the lower profile.
The broader result only requires convergence of the clipped scale. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {t z : ℝ}

theorem floor18_finite (ho : ∀ᶠ i in l, 0 < b i ∧ Orbit11Opt false (1+b i) (h i) (p i))
    (hb : Tendsto b l (𝓝 0))
    (ht : Tendsto (fun i => floor18T (b i) (h i)) l (𝓝 t))
    (hu : Tendsto (fun i => floor18U (n i) (b i)) l (𝓝 z))
    (ht' : 0 < t) (hz : t ≤ z) :
    Floor18Limits l b p t (min z (max t floor18Z)) := by
  have h := hu.min (ht.max (tendsto_const_nhds (x := floor18Z)))
  exact floor18_result ho hb ht h ht' (lt_min (ht'.trans_le hz)
    (ht'.trans_le (le_max_left _ _)))

theorem floor18_infinite (ho : ∀ᶠ i in l, 0 < b i ∧ Orbit11Opt false (1+b i) (h i) (p i))
    (hb : Tendsto b l (𝓝 0))
    (ht : Tendsto (fun i => floor18T (b i) (h i)) l (𝓝 t))
    (hu : Tendsto (fun i => floor18U (n i) (b i)) l atTop)
    (ht' : 0 < t) :
    Floor18Limits l b p t (max t floor18Z) := by
  have hs := ht.max (tendsto_const_nhds (x := floor18Z))
  refine floor18_result ho hb ht ?_ ht' (ht'.trans_le (le_max_left _ _))
  apply hs.congr'
  have hx : max t floor18Z < max t floor18Z + 1 := by linarith
  filter_upwards [hu.eventually (eventually_ge_atTop (max t floor18Z+1)),
    (tendsto_order.mp hs).2 _ hx] with i hi hi'
  exact (min_eq_right (hi'.le.trans hi)).symm

end Selection
