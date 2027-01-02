import Run18TailMomentTop

/-! The same comparison is invertible at every positive tail scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {u x h w r m v : ℝ}

variable {ι : Type*} {F : Filter ι} {b f X W : ι → ℝ}

theorem tailmoment18_identity (s : TailMoment18 u h x w) (hr : 0 < r) :
    ((1-(1-x)^(1+u))/r-(1-exp (-(u*h)))/r)/(x^(1+u)/r) = w := by
  rw [← sub_div,div_div_div_cancel_right₀ hr.ne',
    div_eq_iff (rpow_pos_of_pos s.tail.1 _).ne']
  linarith only [s.power]

theorem tailmoment18_recover (hv : 0 < v) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hs : ∀ᶠ i in F, TailMoment18 (b i) (f i) (X i) (W i))
    (ht : Tendsto (fun i => X i/centerlaw18R (b i)) F (𝓝 v)) :
    Tendsto W F (𝓝 ((v-m*centerlaw18L)/(v*exp (-horizon18Z)))) := by
  have ht' := tailmoment18_top hb hs ht
  have hh := tailmoment18_powers hv hb (hs.mono fun _ h => h.tail.1) ht
  apply ((ht'.sub (centerlaw18_deficit hb hm)).div hh (mul_pos hv (exp_pos _)).ne').congr'
  filter_upwards [hs] with i hi
  exact tailmoment18_identity hi (centerlaw18_radius (b i))

end Selection
