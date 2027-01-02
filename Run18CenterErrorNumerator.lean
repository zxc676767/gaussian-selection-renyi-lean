import Run18CenterErrorResidual
import Run18QuantileLawResult

/-! The log correction in the normal quantile agrees with the shift
in the critical center up to little-oh of the order increment. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u : ℝ}

def centererr18N (u : ℝ) := exp (u*centerlaw18K u) - 1 -
  u * (quant18X (centerlaw18K u) * (quant18H (centerlaw18K u) / √2))

theorem centererr18_numerator (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => centerlaw18K (b i) * centererr18N (b i)) F (𝓝 0) := by
  have he := quant18_product.comp (centerlaw18_escape hb)
  have ht := (centerlaw18_center hb).mul ((centererr18_residual hb).sub he)
  rw [sub_zero,mul_zero] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2] with i hi
  have hu : 0 < b i := hi
  dsimp only [Function.comp_apply,centererr18N,centererr18A]
  field_simp
  ring

theorem centererr18_exp_limit (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => exp (b i * centerlaw18K (b i))-1) F (𝓝 (2*horizon18Z)) := by
  have he := ((Real.continuous_exp.tendsto horizon18Z).comp (centerlaw18_center hb)).sub_const 1
  rw [horizon18_root.2.1,add_sub_cancel_left] at he
  exact he

end Selection
