import Run18FloorMass
import Run18FloorLimits

noncomputable section
open Real Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {t z : ℝ}

def floor18H (t z : ℝ) := (exp (-t/2)-exp (-z/2))/(1-exp (-z/2))

theorem floor18_head (hc : ∀ᶠ i in l, Floor18Case (b i) (h i) (p i))
    (hb : Tendsto b l (𝓝 0))
    (ht : Tendsto (fun i => floor18T (b i) (h i)) l (𝓝 t))
    (hv : Tendsto (fun i => floor18V (n i) (b i) (h i)) l (𝓝 z))
    (ht' : 0 < t) (hz : 0 < z) :
    Tendsto (fun i => topValue (p i)) l (𝓝 (floor18H t z)) := by
  have hs := floor18_optimal hc hb ht hv ht' hz
  have hr := (hb.mul_const (log 2)).add ((hb.const_mul 2).div hs hz.ne')
  rw [zero_mul,mul_zero,zero_div,zero_add] at hr
  have he : Tendsto (fun i => floor18A (floor18T (b i) (h i)) -
      (1-topValue (p i))*floor18A (floor18S (p i) (b i))) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (hc.mono fun _ hi => hi.mass.1) (hc.mono fun _ hi => hi.mass.2)
  have ha := floor18_a_pos hz
  have hu := (tendsto_const_nhds (x := (1:ℝ))).sub
    (((floor18_a_limit ht).sub he).div (floor18_a_limit hs) ha.ne')
  have hx : 1-(floor18A t-0)/floor18A z = floor18H t z := by
    rw [sub_zero,one_sub_div ha.ne',floor18A,floor18A,floor18H]
    congr 1
    ring
  rw [hx] at hu
  apply hu.congr'
  filter_upwards [hc] with i hi
  have hd := floor18_a_pos hi.location.1
  change 1 - (floor18A (floor18T (b i) (h i)) - (floor18A (floor18T (b i) (h i)) -
      (1-topValue (p i))*floor18A (floor18S (p i) (b i)))) /
    floor18A (floor18S (p i) (b i)) = topValue (p i)
  rw [sub_sub_cancel,mul_div_cancel_right₀ _ hd.ne',sub_sub_cancel]

end Selection
