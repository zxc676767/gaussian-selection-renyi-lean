import Run18TwinLevelBase

/-! Each signed branch gives a genuine cost at its own entropy, with finite limits at either end. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ}

theorem twinlevel18_scale (hk : 0 < k) (hm : 0 < m) (ha : 1 < α) (hd : 0 < d) :
    Orbit11Scale k 0 m α (twinlevel18H k m α d) (1/2) d :=
  ⟨hd,(twinlevel18_exp hk hm ha d).symm⟩

theorem twinlevel18_range (hk : 0 < k) (hm : 0 < m) (ha : 1 < α) (hd : 0 < d) :
    twinlevel18H k m α d ∈ Ioo (log k) (log ((k:ℝ)+m)) := by
  simpa only [Nat.cast_zero,add_zero,Set.mem_Ioo] using
    (twinlevel18_shape hk hm).scale_range ha (twinlevel18_scale hk hm ha hd)

theorem twinlevel18_result (hk : 0 < k) (hm : 0 < m) (ha : 1 < α) (hd : 0 < d) :
    orbit11Track k 0 m α (twinlevel18H k m α d) (1/2) = twinray18W k m d := by
  rw [orbit11Track,if_neg hm.ne',
    orbit11_direct_scale (twinlevel18_shape hk hm) ha (twinlevel18_scale hk hm ha hd),
    twinray18_value hk hm hd]

theorem twinlevel18_limit (hk : 0 < k) (hm : 0 < m) (ha : 1 < α) :
    Tendsto (twinlevel18H k m α) atTop (𝓝 (log k)) := by
  have ht := (((twinlevel18_shape hk hm).power_limit ha).log (exp_pos _).ne').div_const (1-α)
  rw [log_exp,mul_div_cancel_left₀ _ (sub_ne_zero.mpr ha.ne)] at ht
  exact ht

end Selection
