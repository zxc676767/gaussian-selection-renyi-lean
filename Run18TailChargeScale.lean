import Run18TailChargeBounds

/-! Sharp leading scale for the tangent error. Both bounds remain
valid when the scaled deleted mass is zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

theorem tailcharge18_scale (hu : 0 < u) (hv : u ≤ 1) (hx : 0 < x) (hy : x ≤ 1)
    (hs : 0 < s) :
    (1+u)/2*((1-x)/s)^2 ≤ tailcharge18A u x / (u*s^2) ∧
    tailcharge18A u x / (u*s^2) ≤ (1+u)/2*((1-x)/s)^2 / x := by
  have he : 0 < u*s^2 := by positivity
  have hh : (1+u)/2*((1-x)/s)^2 * (u*s^2) = u*(1+u)/2*(1-x)^2 := by
    field_simp
    ring
  obtain ⟨hl,hr⟩ := tailcharge18_bounds hu hv hx hy
  constructor
  · rwa [le_div_iff₀ he,hh]
  rw [le_div_iff₀ hx,div_mul_eq_mul_div,div_le_iff₀ he,hh,mul_comm _ x]
  exact hr

theorem tailcharge18_leader {r g : ι → ℝ}
    (hr : Tendsto r F (𝓝 0)) (hs : ∀ᶠ i in F, 0 < r i)
    (hg : Tendsto (fun i => (1-g i)/r i) F (𝓝 m)) :
    Tendsto g F (𝓝 1) := by
  have ht := (hg.mul hr).const_sub 1
  rw [mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [hs] with i hi
  rw [div_mul_cancel₀ _ hi.ne',sub_sub_cancel]

end Selection
