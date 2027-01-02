import Run18ShannonTail
import Run18BandTestInput

/-! Entropy tends to zero in the critical logarithmic scaling.
The parameter may follow any filter. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {z : ℝ} {n : ℕ}

theorem horizon18_escape (hz : 0 < z) (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto (fun i => b i*g i) F (𝓝 z)) : Tendsto g F atTop := by
  have ht := hg.mul_atTop hz (tendsto_inv_nhdsGT_zero.comp hb)
  apply ht.congr'
  filter_upwards [tendsto_nhdsWithin_iff.mp hb |>.2] with i hi
  have hp : 0 < b i := hi
  change b i*g i*(b i)⁻¹ = g i
  field_simp

theorem horizon18_input (hz : 0 < z) (hb : Tendsto b F (𝓝[>] 0))
    (hf : ∀ᶠ i in F, 0 < f i)
    (ht : Tendsto (fun i => b i*log (1/f i)) F (𝓝 z)) :
    Tendsto f F (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,hf⟩
  have hg := horizon18_escape hz hb (g := fun i => log (1/f i)) ht
  apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp hg).congr'
  filter_upwards [hf] with i hi
  change exp (-log (1/f i)) = f i
  rw [one_div,log_inv,neg_neg,exp_log hi]

theorem horizon18_log (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => b i*log (1/b i)) F (𝓝 0) := by
  have hl := shannon18_log.comp (tendsto_inv_nhdsGT_zero.comp hb)
  simpa only [Function.comp_def,one_div,div_inv_eq_mul,mul_comm] using hl

end Selection
