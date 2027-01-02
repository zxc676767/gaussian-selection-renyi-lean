import Run18OrderCostPower

/-! Strict monotonicity traps the root between any two nearby radii without differentiating an inverse. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j : ℕ} {f : ℝ → ℝ}

theorem ordercost18_inverse (hk : 0 < k) (hm : 0 < m)
    (hh : h ∈ Ioo (log k) (log ((k:ℝ)+m))) (ha : 1 < α) :
    ContinuousAt (fun t => orbit11Direct k 0 m t h (1/2)) α := by
  let R := fun t => orbit11Direct k 0 m t h (1/2)
  have hs (t : ℝ) (ht : 1 < t) : 0 < R t ∧ ordercost18E k m h (R t) t = 0 :=
    ordercost18_root hk hm hh ht
  obtain ⟨hp,hz⟩ := hs α ha
  show Tendsto R (𝓝 α) (𝓝 (R α))
  apply tendsto_order.mpr
  constructor
  · intro x hx
    rcases le_or_gt x 0 with he|he
    · filter_upwards [Ioi_mem_nhds ha] with t ht
      exact he.trans_lt (hs t ht).1
    have he' : ordercost18E k m h x α < 0 :=
      (ordercost18_strict hk hm ha h he.le hp.le hx).trans_eq hz
    filter_upwards [Ioi_mem_nhds ha,(ordercost18_power (m:=m) hk h x α).tendsto.eventually
      (Iio_mem_nhds he')] with t ht ht'
    have hu := hs t ht
    exact ((ordercost18_strict hk hm ht h).lt_iff_lt he.le hu.1.le).mp
      (lt_of_lt_of_eq ht' hu.2.symm)
  intro x hx
  have he := hp.trans hx
  have he' : 0 < ordercost18E k m h x α :=
    hz.symm.trans_lt (ordercost18_strict hk hm ha h hp.le he.le hx)
  filter_upwards [Ioi_mem_nhds ha,(ordercost18_power (m:=m) hk h x α).tendsto.eventually
    (Ioi_mem_nhds he')] with t ht ht'
  have hu := hs t ht
  exact ((ordercost18_strict hk hm ht h).lt_iff_lt hu.1.le he.le).mp
    (hu.2.trans_lt ht')

end Selection
