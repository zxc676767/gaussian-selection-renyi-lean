import Run18TailMomentBounds
import Run18CenterLawEntropy

/-! A convergent rescaled tail mass determines the leading deficit and
the power of the combined tail. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {u x h w r m v : ℝ}

variable {ι : Type*} {F : Filter ι} {b f X W : ι → ℝ}

theorem tailmoment18_top (hb : Tendsto b F (𝓝[>] 0))
    (hs : ∀ᶠ i in F, TailMoment18 (b i) (f i) (X i) (W i))
    (ht : Tendsto (fun i => X i/centerlaw18R (b i)) F (𝓝 v)) :
    Tendsto (fun i => (1-(1-X i)^(1+b i))/centerlaw18R (b i)) F (𝓝 v) := by
  have hl := (((tendsto_nhdsWithin_iff.mp hb).1.const_add 1).mul ht)
  rw [add_zero,one_mul] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hl ?_ ?_
  · filter_upwards [hs] with i hi
    apply div_le_div_of_nonneg_right _ (centerlaw18_radius _).le
    have hh := rpow_le_self_of_le_one (sub_nonneg.mpr hi.tail.2.le)
      (sub_le_self 1 hi.tail.1.le) (le_add_of_nonneg_right hi.pos.le)
    linarith only [hh]
  filter_upwards [hs] with i hi
  change _ ≤ (1+b i)*(X i/centerlaw18R (b i))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (centerlaw18_radius _).le
  have hh := tailmass18_top (sub_nonneg.mpr hi.tail.2.le) hi.pos
  linarith only [hh]

theorem tailmoment18_powers (hv : 0 < v) (hb : Tendsto b F (𝓝[>] 0))
    (hx : ∀ᶠ i in F, 0 < X i)
    (ht : Tendsto (fun i => X i/centerlaw18R (b i)) F (𝓝 v)) :
    Tendsto (fun i => X i^(1+b i)/centerlaw18R (b i)) F (𝓝 (v*exp (-horizon18Z))) := by
  have hh := ht.rpow (tendsto_nhdsWithin_iff.mp hb).1 (Or.inl hv.ne')
  rw [Real.rpow_zero] at hh
  have hl := ht.mul (hh.mul (centerlaw18_pow_limit hb))
  rw [one_mul] at hl
  apply hl.congr'
  filter_upwards [hx] with i hi
  have hr := centerlaw18_radius (b i)
  change X i/centerlaw18R (b i)*((X i/centerlaw18R (b i))^b i*centerlaw18R (b i)^b i) = _
  rw [div_rpow hi.le hr.le,div_mul_cancel₀ _ (rpow_pos_of_pos hr _).ne',
    rpow_add hi,rpow_one,div_mul_eq_mul_div]

end Selection
