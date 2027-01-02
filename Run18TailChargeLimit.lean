import Run18TailChargeScale

/-! Exact leading coefficient of the tangent error along any
shrinking positive scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

theorem tailcharge18_limit (hb : Tendsto b F (𝓝[>] 0))
    (hr : Tendsto r F (𝓝 0)) (hs : ∀ᶠ i in F, 0 < r i)
    (hg : Tendsto (fun i => (1-g i)/r i) F (𝓝 m)) (hx : ∀ᶠ i in F, g i ≤ 1) :
    Tendsto (fun i => tailcharge18A (b i) (g i) / (b i*(r i)^2)) F (𝓝 (m^2/2)) := by
  have ht := tailcharge18_leader hr hs hg
  obtain ⟨hu,hv⟩ := tendsto_nhdsWithin_iff.mp hb
  have hl := ((hu.const_add 1).div_const 2).mul (hg.pow 2)
  rw [add_zero,show 1/2*m^2 = m^2/2 by ring] at hl
  have hh := hl.div ht one_ne_zero
  rw [div_one] at hh
  have he := (hv.and (hu.eventually (gt_mem_nhds zero_lt_one))).and
    ((ht.eventually (lt_mem_nhds zero_lt_one)).and (hx.and hs))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [he] with i hi
    exact (tailcharge18_scale hi.1.1 (le_of_lt hi.1.2) hi.2.1 hi.2.2.1 hi.2.2.2).1
  filter_upwards [he] with i hi
  exact (tailcharge18_scale hi.1.1 (le_of_lt hi.1.2) hi.2.1 hi.2.2.1 hi.2.2.2).2

end Selection
