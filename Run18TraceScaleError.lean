import Run18TraceScaleDerivative
import Run18TraceScalePrice
import Run18TraceLawRange

/-! The leader correction to the slope vanishes along every positive limiting mass path. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trscale18_bound (hu : 0 < u) (hu' : u ≤ 1) (hy : y ∈ tailcurve18Range n u) :
    |trscale18E n u y| ≤ |tailcurve18D u*centerlaw18R u| * ((n:ℝ)*y) := by
  have hh := (tracech18_pos hy).le
  have hl := tracech18_small hy
  have hj := self_le_rpow_of_le_one hh hl hu'
  have hm := Real.rpow_le_one hh hl hu.le
  rw [trscale18E,abs_mul,abs_of_nonneg (sub_nonneg.mpr hm),abs_mul,
    abs_of_pos (centerlaw18_radius _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [mul_left_comm]
  exact (sub_le_sub_left hj 1).trans (by rw [tracech18L,sub_sub_cancel])

theorem trscale18_error (n : ℕ) (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 m)) :
    Tendsto (fun i => trscale18E n (b i) (g i)) F (𝓝 0) := by
  have hu := (trscale18_small hb).abs.mul (hg.const_mul (n:ℝ))
  rw [abs_zero,zero_mul] at hu
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (tendsto_nhdsWithin_iff.mp hb).1.eventually (gt_mem_nhds zero_lt_one),
    tailcurve18_path n hp hb hg] with i hi ht hh
  exact trscale18_bound hi (le_of_lt ht) hh

end Selection
