import Run18DropShape

/-! The two prescribed entropy levels. The first leading term is exact
for all dimensions simultaneously, and the other is uniformly close. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def drop18H : ℝ := log 2 / 2

theorem drop18_mid : 0 < drop18H ∧ drop18H < log 2 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  exact ⟨half_pos hp,half_lt_self hp⟩

theorem drop18_start :
    ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < rare18H b ∧ rare18H b < drop18H ∧
      ∀ n, apex18Goal n b (rare18H b) = min (floor18U n b) dagger18Z := by
  have hd := rare18_d.1
  have ht := (tendsto_order.mp (floor18_mesh_limit rare18_zero)).2 _
    (floor18_z_pos.trans dagger18_point.bounds.1)
  filter_upwards [rare18_ready,Ioc_mem_nhdsGT (show 0 < rare18D/6 by positivity),ht]
    with b he hb hm
  have hp := hb.1
  refine ⟨he.1.level.1,?_,?_⟩
  · have h : 3 ≤ rare18D/(2*b) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hb.2])
    have hl : 4 ≤ exp (rare18D/(2*b)) := by linarith only [h,add_one_le_exp (rare18D/(2*b))]
    rw [rare18H,exp_neg,←one_div,drop18H]
    exact (one_div_le_one_div_of_le (by norm_num) hl).trans_lt (by linarith only [log_two_gt_d9])
  intro n
  have hv : floor18T b (rare18H b) ≤ dagger18Z :=
    (mul_le_mul_of_nonneg_left he.1.level.2.le (by positivity : 0 ≤ 2*b)).trans hm.le
  rw [apex18Goal,he.2.1,max_eq_left hd.le,crest18_peak.2,max_eq_right hv]

theorem drop18_finish :
    Tendsto (fun b : ℝ => max (floor18T b drop18H)
      (crest18U (max (rare18T b drop18H) 0))) (𝓝[>] 0) (𝓝 floor18Z) := by
  have ht := (rare18_zero.const_mul 2).mul_const drop18H
  rw [mul_zero,zero_mul] at ht
  have hd := ((rare18_zero.const_mul (-2)).mul_const (log drop18H)).max
    (tendsto_const_nhds (x := (0:ℝ)))
  rw [mul_zero,zero_mul,max_self] at hd
  have he := ht.max (law18_crest (b := fun b => b) (h := fun _ => drop18H) le_rfl hd)
  rw [crest18_zero,max_eq_right floor18_z_pos.le] at he
  exact he

end Selection
