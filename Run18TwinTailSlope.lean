import Run18TwinSecantResult
import Run18TwinInverseResult

/-! The reward eventually decreases faster than any locally Lipschitz function of the power sum. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ}

theorem twintail18_slope (ha : 1 < α) (hk : 0 < k) (hm : 0 < m)
    (hf : AnalyticAt ℝ f (exp ((1-α)*log k))) :
    ∃ a : ℝ, StrictAntiOn
      (fun r => twinray18W k m r - f (orbit11Power k 0 m α (1/2) r)) (Ioi a) := by
  obtain ⟨K,s,hs,hK⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  have H := twinlevel18_shape hk hm
  obtain ⟨a,ha'⟩ := eventually_atTop.1 ((H.power_limit ha).eventually (eventually_mem_set.mpr hs))
  have hp : 0 < α := zero_lt_one.trans ha
  refine ⟨max a (α*K),?_⟩
  intro x hx y hy hxy
  obtain ⟨hx',hx''⟩ := max_lt_iff.mp (mem_Ioi.mp hx)
  have hx0 : 0 ≤ x := (mul_nonneg hp.le K.coe_nonneg).trans hx''.le
  have he := H.power_strict ha (mem_Ici.mpr hx0) (mem_Ici.mpr (hx0.trans hxy.le)) hxy
  have hg := hK.dist_le_mul _ (ha' x hx'.le) _ (ha' y (hx'.trans hxy).le)
  rw [Real.dist_eq,Real.dist_eq,abs_sub_comm (orbit11Power _ _ _ _ _ x),
    abs_of_pos (sub_pos.mpr he)] at hg
  have hlt := (mul_lt_mul_of_pos_right hx'' (sub_pos.mpr he)).trans_le
    (twinsecant18_result ha hk hm hx0 hxy)
  have hv := (le_abs_self _).trans hg
  dsimp only
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hlt,mul_le_mul_of_nonneg_left hv hp.le]

end Selection
