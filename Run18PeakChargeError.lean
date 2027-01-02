import Run18PeakChargeSlope

/-! The scaled slope error from using a binary leader is small along every path of frozen mass of order the centering scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {i : Fin (n+1)} {P : ι → Fin (n+1) → ℝ} {I J : ι → Fin (n+1)}
variable {w d : ℝ} {W X Y : ι → ℝ}

def peakch18E (u w z : ℝ) :=
  tailcurve18D u * (peakch18G u 1 z - peakch18G u w z)

theorem peakch18_bound (hu : 0 < u) (hs : u ≤ 1) (hw : w ≤ 1) (hz : 0 < y)
    (hh : centerlaw18R u*y < w) :
    |peakch18E u w y| ≤ |tailcurve18D u * centerlaw18R u| * ((1-w)/centerlaw18R u+y) := by
  have hr := centerlaw18_radius u
  have hv := (mul_pos hr hz).le
  have hl := (sub_pos.mpr hh).le
  have h1 : w-centerlaw18R u*y ≤ 1-centerlaw18R u*y := sub_le_sub hw le_rfl
  have h2 := sub_le_self 1 hv
  have h3 := Real.rpow_le_rpow hl h1 hu.le
  have h4 := Real.rpow_le_one (hl.trans h1) h2 hu.le
  have h5 := self_le_rpow_of_le_one hl (h1.trans h2) hs
  rw [peakch18E,peakch18G,peakch18G,sub_sub_sub_cancel_right,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr h3),abs_mul,abs_of_pos hr,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [mul_add,mul_div_cancel₀ _ hr.ne']
  linarith only [h4,h5]

theorem peakch18_error (ht : 0 < t) (hb : Tendsto b F (𝓝[>] 0))
    (hw : Tendsto W F (𝓝 1)) (hl : ∀ᶠ k in F, W k ≤ 1)
    (hd : Tendsto (fun k => (1-W k)/centerlaw18R (b k)) F (𝓝 d))
    (hx : Tendsto X F (𝓝 t)) :
    Tendsto (fun k => peakch18E (b k) (W k) (X k)) F (𝓝 0) := by
  have hu := (trscale18_small hb).abs.mul (hd.add hx)
  rw [abs_zero,zero_mul] at hu
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (tendsto_nhdsWithin_iff.mp hb).1.eventually (gt_mem_nhds zero_lt_one),hl,
    peakch18_interval ht hb hw hx hx] with k hi hu' he hh
  exact peakch18_bound hi (le_of_lt hu') he (hh _ (left_mem_Icc.mpr le_rfl)).1
    (hh _ (left_mem_Icc.mpr le_rfl)).2

end Selection
