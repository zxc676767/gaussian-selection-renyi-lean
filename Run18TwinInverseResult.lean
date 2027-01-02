import Run18TwinInverseEntropy

/-! Analytic dependence of both binary costs on entropy in their entire open range. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ}

theorem twininverse18_exists (hk : 0 < k) (hm : 0 < m) (ha : 1 < α)
    (hh : h ∈ Ioo (log k) (log ((k:ℝ)+m))) :
    ∃ d > 0, twinlevel18H k m α d = h := by
  obtain ⟨r,hs,_⟩ := (twinlevel18_shape hk hm).scale_unique ha hh.1
    (by simpa only [Nat.cast_zero,add_zero] using hh.2)
  refine ⟨r,hs.1,?_⟩
  rw [twinlevel18H,hs.2,Real.log_exp,mul_div_cancel_left₀ _ (sub_ne_zero.mpr ha.ne)]

theorem twininverse18_direct (hk : 0 < k) (hm : 0 < m) (ha : 1 < α)
    (hh : h ∈ Ioo (log k) (log ((k:ℝ)+m))) :
    AnalyticAt ℝ (fun y => orbit11Direct k 0 m α y (1/2)) h := by
  obtain ⟨r,hr,rfl⟩ := twininverse18_exists hk hm ha hh
  apply twininverse18_local (twininverse18_entropy hk hm ha r) (twininverse18_neg hk hm ha hr).ne
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact orbit11_direct_scale (twinlevel18_shape hk hm) ha (twinlevel18_scale hk hm ha ht)

theorem twininverse18_result (hk : 0 < k) (hm : 0 < m) (ha : 1 < α)
    (hh : h ∈ Ioo (log k) (log ((k:ℝ)+m))) :
    AnalyticAt ℝ (fun y => orbit11Track k 0 m α y (1/2)) h := by
  have he := twininverse18_direct hk hm ha hh
  apply ((twinray18_result hk hm _).comp he).congr
  filter_upwards [isOpen_Ioo.mem_nhds hh] with y hy
  obtain ⟨r,hr,rfl⟩ := twininverse18_exists hk hm ha hy
  simp only [Function.comp_apply,
    orbit11_direct_scale (twinlevel18_shape hk hm) ha (twinlevel18_scale hk hm ha hr),
    twinlevel18_result hk hm ha hr]

end Selection
