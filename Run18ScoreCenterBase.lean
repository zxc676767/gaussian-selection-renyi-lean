import Run18ScoreLimitForce
import Run18CenterErrorResidual
import Run18HorizonSlope

/-! Two ways to approach the centered threshold. A fixed positive shift changes the entropy term by the exponential of the limiting scaled center times the shift. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

variable {b : ι → ℝ}

def scorecenter18A (z : ℝ) := 2*z-log (4*π*z)+1

theorem scorecenter18_base (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun s => scorelim18T (b s) (centerlaw18K (b s)) -
      scorecenter18A (centerlaw18K (b s))) F (𝓝 0) := by
  apply (centererr18_residual hb).congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2] with s hs
  have hu : 0 < b s := hs
  rw [centererr18A,sub_div,mul_div_cancel_left₀ _ hu.ne']
  rfl

theorem scorecenter18_move (hb : Tendsto b F (𝓝[>] 0)) (hd : 0 < d)
    (hf : Tendsto (fun s => f s - centerlaw18K (b s)) F (𝓝 d)) :
    Tendsto (fun s => scorelim18T (b s) (f s) - scorelim18T (b s) (centerlaw18K (b s)))
      F (𝓝 (exp horizon18Z * d)) := by
  have hz : Tendsto (fun s => b s*(f s-centerlaw18K (b s))) F (𝓝[>] 0) := by
    have ht := (tendsto_nhdsWithin_iff.mp hb).1.mul hf
    rw [zero_mul] at ht
    refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
    filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,hf.eventually (lt_mem_nhds hd)]
      with s hu hs using mul_pos hu hs
  have he := (Real.continuous_exp.tendsto _).comp (centerlaw18_center hb)
  have ht := he.mul ((horizon18_pos hz).mul hf)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,hf.eventually (lt_mem_nhds hd)]
    with s hu hs
  have hu' : 0 < b s := hu
  dsimp only [Function.comp_apply,scorelim18T]
  rw [← div_div,div_mul_cancel₀ _ hs.ne',mul_sub (b s),Real.exp_sub]
  field_simp
  ring

end Selection
