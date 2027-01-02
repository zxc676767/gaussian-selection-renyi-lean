import Run18HorizonLimit
import Run18LowEndsResult

/-! The complementary supercritical limit, including both least
stopping depths for the maximum. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {z : ℝ} {n : ℕ}

theorem horizon18_sqrt : Tendsto (fun x : ℝ => √x) atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  filter_upwards [eventually_ge_atTop (c^2)] with x hx
  exact (le_abs_self _).trans ((sqrt_sq_eq_abs c).symm.trans_le (sqrt_le_sqrt hx))

theorem horizon18_large [NeZero n] (hn : 3 ≤ n) (hz : horizon18Z < z)
    (hb : Tendsto b F (𝓝[>] 0)) (hf : ∀ᶠ i in F, 0 < f i)
    (ht : Tendsto (fun i => b i*log (1/f i)) F (𝓝 z)) :
    ∀ᶠ i in F, Peak18Exact n (1+b i) (f i) ∧ LowEnds18Minimum n (1+b i) (f i) := by
  have h0 := zero_lt_one.trans horizon18_root.1
  have hp := h0.trans hz
  have hh := horizon18_input hp hb hf ht
  have hl := horizon18_floor hb hh ht
  have hk := horizon18_escape hp hb (g := fun i => bandtest18K (f i)) hl
  have hu := (min12_J_deriv hp.ne').continuousAt.tendsto.comp hl
  let C := 2*(2+√(2*log (↑(n-1 : ℕ):ℝ)))
  have hs := ((tendsto_const_nhds (x := C)).div_atTop (horizon18_sqrt.comp hk)).const_add 2
  rw [add_zero] at hs
  have he : 2 < min12J z := horizon18_root.2.2.symm.trans_lt (bandtest18_growth h0 hp hz)
  filter_upwards [horizon18_compare hs hu he,horizon18_domain hb hh] with i hi h
  apply (theorem27 hn h.1 h.2.1).1
  rw [BandTest18Large,add_sub_cancel_left]
  exact hi

end Selection
