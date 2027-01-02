import Run18ThresholdStrict
import Run18ThresholdDct

/-! Recovering the bounded offset. Comparison at two fixed deficits suffices. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {j m : ℕ} {u v : ℝ}

theorem threshold18_root (hj : 0 < j) (hu : u ∈ Ioc (0:ℝ) (1/((j:ℝ)+1))) :
    ∃! d, 0 ≤ d ∧ threshold18W j d = u := by
  obtain ⟨r,hr,he⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((threshold18_atTop hj).eventually (gt_mem_nhds hu.1))).exists
  have hv : u ≤ threshold18W j 0 := by rw [threshold18_zero]; exact hu.2
  obtain ⟨d,hd,hd'⟩ := intermediate_value_Icc' hr (threshold18_continuous j).continuousOn
    ⟨le_of_lt he,hv⟩
  exact ⟨d,⟨hd.1,hd'⟩,fun _ h => (threshold18_W_strict hj).injective (h.2.trans hd'.symm)⟩

theorem threshold18_inverse {ι : Type*} {F : Filter ι} {y x d : ι → ℝ}
    (hj : 0 < j) (hv : threshold18W j v = u)
    (hx : Tendsto x F atTop) (hy : Tendsto y F (𝓝 u))
    (he : ∀ᶠ i in F, y i = winning18B j m (d i) (x i)) :
    Tendsto d F (𝓝 v) := by
  rw [← hv] at hy
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have hh := Filter.Tendsto.eventually_lt hy ((threshold18_limit j m r).comp hx)
      (threshold18_W_strict hj hr)
    filter_upwards [he,hh] with i hi hi'
    rw [hi] at hi'
    exact lt_of_not_ge (fun H => (not_le.mpr hi') ((threshold18_strict hj m (x i)).antitone H))
  intro r hr
  have hh := Filter.Tendsto.eventually_lt ((threshold18_limit j m r).comp hx) hy
    (threshold18_W_strict hj hr)
  filter_upwards [he,hh] with i hi hi'
  rw [hi] at hi'
  exact lt_of_not_ge (fun H => (not_le.mpr hi') ((threshold18_strict hj m (x i)).antitone H))

end Selection
