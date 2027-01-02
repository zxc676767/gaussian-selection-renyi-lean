import Run18HorizonNormalize
import Run18HorizonDeficit

/-! Both input endpoints have the same scaled limit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {z : ℝ} {n : ℕ}

theorem horizon18_floor (hb : Tendsto b F (𝓝[>] 0)) (hf : Tendsto f F (𝓝[>] 0))
    (ht : Tendsto (fun i => b i*log (1/f i)) F (𝓝 z)) :
    Tendsto (fun i => b i*bandtest18K (f i)) F (𝓝 z) :=
  horizon18_normalize zero_lt_one hb (tendsto_nhdsWithin_iff.mp hf).2 ht
    (g := fun i => exp (f i)-1) (horizon18_pos hf)

theorem horizon18_ceiling (hn : 3 ≤ n)
    (hb : Tendsto b F (𝓝[>] 0)) (hf : Tendsto f F (𝓝[>] 0))
    (ht : Tendsto (fun i => b i*log (1/f i)) F (𝓝 z)) :
    Tendsto (fun i => b i*bandtest18U n (1+b i) (f i)) F (𝓝 z) := by
  have hp : ∀ᶠ i in F, 0 < f i := (tendsto_nhdsWithin_iff.mp hf).2
  have hq : ∀ᶠ i in F, 0 < b i*f i := by
    filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,hp] with i hi hj
    exact mul_pos hi hj
  have hr : 0 < (↑(n-1 : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  exact horizon18_normalize hr hb hq (horizon18_product hb hp ht)
    (g := fun i => 1-exp ((1-(1+b i))*f i/(1+b i))) (horizon18_deficit hb hf)

end Selection
