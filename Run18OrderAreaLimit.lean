import Run18OrderAreaInterval
import Run18OrderCostResult

/-! The integrated deficit varies continuously in both endpoints and in the positive order increment by bounded convergence. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j : ℕ} {f : ℝ → ℝ}
variable {s t u' v : ℝ} {ι : Type*} {F : Filter ι} {B X Y : ι → ℝ}

variable [NeZero n]

theorem orderarea18_point (hb : 0 < b) (hb' : Tendsto B F (𝓝 b))
    (hx : Tendsto X F (𝓝 x)) (hy : Tendsto Y F (𝓝 y)) (hs : s ≠ x) (ht : s ≠ y) (i : ℕ) :
    Tendsto (fun j => orderarea18K n i (B j) (X j) (Y j) s) F
      (𝓝 (orderarea18K n i b x y s)) := by
  have he := orderarea18_eventually hx hy hs ht
  have hl : Tendsto (fun j => 1 + B j) F (𝓝 (1+b)) := tendsto_const_nhds.add hb'
  by_cases h : s ∈ Ioo x y
  · rw [orderarea18K,indicator_of_mem h]
    apply ((ordercost18_result (n:=n) (lt_add_of_pos_right 1 hb) i s).tendsto.comp hl).congr'
    filter_upwards [he] with j hj
    rw [orderarea18K,indicator_of_mem (hj.mpr h)]
    rfl
  rw [orderarea18K,indicator_of_not_mem h]
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with j hj
  rw [orderarea18K,indicator_of_not_mem (mt hj.mp h)]

theorem orderarea18_limit [F.IsCountablyGenerated] (hb : 0 < b) (hb' : Tendsto B F (𝓝 b))
    (hx : Tendsto X F (𝓝 x)) (hy : Tendsto Y F (𝓝 y)) (i : ℕ) :
    Tendsto (fun j => orderarea18I n i (B j) (X j) (Y j)) F (𝓝 (orderarea18I n i b x y)) := by
  have hi : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioo (0:ℝ) (log n))) :=
    integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun j => orderarea18K n i (B j) (X j) (Y j)) (f:=orderarea18K n i b x y)
    (fun _ => 1) ?_ ?_ hi ?_
  · filter_upwards [hb'.eventually (Ioi_mem_nhds hb)] with j hj
    exact (orderarea18_meas (mem_Ioi.mp hj) i _ _).aestronglyMeasurable
  · filter_upwards [hb'.eventually (Ioi_mem_nhds hb)] with j hj
    filter_upwards with s
    have hu := orderarea18_bounds (n:=n) (mem_Ioi.mp hj) i (X j) (Y j) s
    rw [Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact hu.2
  filter_upwards [orderarea18_ae (n:=n) x,orderarea18_ae (n:=n) y] with s hs ht
  exact orderarea18_point hb hb' hx hy hs ht i

end Selection
