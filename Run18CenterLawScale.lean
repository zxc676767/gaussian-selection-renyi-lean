import Run18CenterLawBase

/-! Leading order of the center and of the exponential radius. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {m u h : ℝ}

def centerlaw18Q (u : ℝ) := u*(log (4*π*horizon18Z/u)-1)/(2*horizon18Z-1)

theorem centerlaw18_identity (hu : 0 < u) :
    u*centerlaw18K u = horizon18Z-centerlaw18Q u := by
  rw [centerlaw18K,mul_sub,mul_div_cancel₀ _ hu.ne',centerlaw18Q,← mul_div_assoc]

theorem centerlaw18_q (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => centerlaw18Q (b i)) F (𝓝 0) := by
  have hp : 0 < 4*π*horizon18Z := mul_pos (mul_pos (by norm_num) pi_pos) centerlaw18_z
  have hb' := tendsto_nhdsWithin_iff.mp hb
  have hl := ((hb'.1.mul_const (log (4*π*horizon18Z)-1)).add
    (horizon18_log hb)).div_const (2*horizon18Z-1)
  rw [zero_mul,zero_add,zero_div] at hl
  apply hl.congr'
  filter_upwards [hb'.2] with i hi
  have hi' : 0 < b i := hi
  rw [centerlaw18Q,log_div hp.ne' hi'.ne',one_div,log_inv]
  ring

theorem centerlaw18_center (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => b i*centerlaw18K (b i)) F (𝓝 horizon18Z) := by
  have ht := (centerlaw18_q hb).const_sub horizon18Z
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [tendsto_nhdsWithin_iff.mp hb |>.2] with i hi using (centerlaw18_identity hi).symm

theorem centerlaw18_escape (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => centerlaw18K (b i)) F atTop :=
  horizon18_escape centerlaw18_z hb (centerlaw18_center hb)

theorem centerlaw18_zero (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => centerlaw18R (b i)) F (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (centerlaw18_escape hb)

end Selection
