import Run18HorizonRoot
import Run18HorizonError
import Run18HorizonEnds
import Run18SpreadResult

/-! Strict margin in the simultaneous test below the transition. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {z : ℝ} {n : ℕ}

theorem horizon18_test (hz : z ∈ Ioo 0 horizon18Z)
    (hb : Tendsto b F (𝓝[>] 0))
    (hu : Tendsto (fun i => b i*bandtest18U n (1+b i) (f i)) F (𝓝 z))
    (he : Tendsto (fun i => regime18E n (bandtest18K (f i))) F (𝓝 0)) :
    ∀ᶠ i in F, Spread18Test n (1+b i) (f i) := by
  have hj := (min12_J_deriv hz.1.ne').continuousAt.tendsto.comp hu
  have ha := (tendsto_nhdsWithin_iff.mp hb).1.const_add 1
  have hl := (ha.mul ((he.const_mul 2).const_add 1)).mul hj
  have hr := (he.const_sub 1).const_mul 2
  have h0 : min12J z < 2 :=
    (bandtest18_growth hz.1 (hz.1.trans hz.2) hz.2).trans_eq horizon18_root.2.2
  have hc := horizon18_compare hl hr (by simpa only [mul_zero,add_zero,sub_zero,
    one_mul,mul_one] using h0)
  filter_upwards [hc] with i hi
  rw [Spread18Test,add_sub_cancel_left]
  exact hi

end Selection
