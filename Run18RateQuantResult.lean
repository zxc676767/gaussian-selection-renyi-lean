import Run18RateQuantProduct
import Run18RateScaleResidual
import Run18TailTaylorScale

/-! The exact nonzero leading term of the scaled linear coefficient in the tail Taylor formula. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ratequant18A := exp horizon18Z / (4*(2*horizon18Z-1)^2)

theorem ratequant18_pos : 0 < ratequant18A := by
  have h : 0 < 2*horizon18Z-1 := by linarith only [horizon18_root.1]
  unfold ratequant18A
  positivity

theorem ratequant18_num (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => centerlaw18K (b i) * centererr18N (b i) / ratescale18R (b i))
      F (𝓝 (horizon18Z*ratescale18A)) := by
  have h := (centerlaw18_center hb).mul ((ratescale18_residual hb).sub
    (ratequant18_product hb centerlaw18_z (centerlaw18_center hb)))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,ratescale18_pos hb] with i hi hr
  have hp : 0 < b i := hi
  unfold centererr18N centererr18A
  field_simp
  ring

theorem ratequant18_result (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => tailtay18A (b i) / ratescale18R (b i)) F (𝓝 ratequant18A) := by
  have hp := centerlaw18_z
  have hd : 0 < 2*horizon18Z-1 := by linarith only [horizon18_root.1]
  have ht := ((quant18_slope_limit.comp (centerlaw18_escape hb)).mul
    (ratequant18_num hb)).div (centererr18_exp_limit hb) (by positivity)
  have he : 1 * (horizon18Z*ratescale18A) / (2*horizon18Z) = ratequant18A := by
    unfold ratescale18A ratequant18A
    field_simp
    ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi hk
  simp only [Pi.div_apply,Function.comp_apply,tailtay18A,centererr18_scaled hi hk]
  ring

end Selection
