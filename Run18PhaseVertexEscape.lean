import Run18RootLowLeft
import Orbit11Joint
import Orbit11PathOrder

/-! Below or at the entropy anchor the radial parameter escapes to infinity at the left endpoint, with no stationarity assumption. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}
variable {F G : ℝ → ℝ} {w : ℝ}
variable {upper : Bool}
open MeasureTheory
variable {r : ℕ}

theorem phasevertex18_power (ha : 1 < α) (hk : 0 < k) (hm : 0 < m)
    (hh : h ≤ log ↑(k+l : ℕ)) (hd : 0 ≤ d) :
    orbit11Power k l m α 0 d < exp ((1-α)*h) := by
  rw [← rootlow18_merge]
  have S : Orbit11Shape (k+l) 0 m (1/2) := ⟨by omega,hm,by norm_num,by norm_num⟩
  have ht : 0 ≤ d+1 := hd.trans (lt_add_one d).le
  have hx := S.power_strict ha (mem_Ici.mpr hd) (mem_Ici.mpr ht) (lt_add_one d)
  refine hx.trans_le (le_trans ?_ (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hh (sub_nonpos.mpr ha.le))))
  apply ge_of_tendsto (S.power_limit ha)
  filter_upwards [eventually_ge_atTop (d+1)] with t h
  exact (S.power_strict ha).monotoneOn (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans h)) h

theorem phasevertex18_escape (ha : 1 < α) (hk : 0 < k) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : h ≤ log ↑(k+l : ℕ)) :
    Tendsto (orbit11Radius k l m α h) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro y
  let d := max 0 y
  have hd : 0 ≤ d := le_max_left _ _
  have hc : ContinuousOn (fun u : ℝ => orbit11Power k l m α u d) (Ici 0) :=
    orbit11_power_joint (U:=fun u => u) (A:=fun _ => α) hk l m continuousOn_id
      (fun _ h => h) continuousOn_const (fun _ _ => ha) hd
  have ht : Tendsto (fun u : ℝ => orbit11Power k l m α u d) (𝓝[>] 0)
      (𝓝 (orbit11Power k l m α 0 d)) :=
    (hc 0 left_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    ht.eventually (Iio_mem_nhds (phasevertex18_power ha hk hm hh hd))] with u hu hp
  have S : Orbit11Shape k l m u := ⟨hk,hm,hu.1,hu.2⟩
  have he := S.scale ha lo hi
  have hp' : orbit11Power k l m α u d < exp ((1-α)*h) := hp
  rw [← he.2] at hp'
  exact (le_max_right 0 y).trans ((S.power_strict ha).lt_iff_lt (mem_Ici.mpr hd)
    (mem_Ici.mpr he.1.le) |>.mp hp').le

end Selection
