import Run18PeakChargeSlope

/-! For unordered inputs approaching the same positive limit, compare both charges to the charge at a common strictly larger input. -/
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

theorem peaktrans18_one (ht : 0 < t) (hb : Tendsto b F (𝓝[>] 0))
    (hw : Tendsto W F (𝓝 1)) (hx : Tendsto X F (𝓝 t)) (hy : Tendsto Y F (𝓝 t))
    (he : ∀ᶠ k in F, X k < Y k) :
    Tendsto (fun k => peakch18C (b k) (W k) (Y k) - peakch18C (b k) (W k) (X k))
      F (𝓝 0) := by
  have hs := (peakch18_slope ht hb hw hx hy he).mul (hy.sub hx)
  rw [sub_self,mul_zero] at hs
  apply hs.congr'
  filter_upwards [he] with k hk
  rw [sec18S,div_mul_cancel₀ _ (sub_pos.mpr hk).ne']

theorem peaktrans18_small (ht : 0 < t) (hb : Tendsto b F (𝓝[>] 0))
    (hw : Tendsto W F (𝓝 1)) (hx : Tendsto X F (𝓝 t)) (hy : Tendsto Y F (𝓝 t)) :
    Tendsto (fun k => peakch18C (b k) (W k) (Y k) - peakch18C (b k) (W k) (X k))
      F (𝓝 0) := by
  let Z k := max (X k) (Y k) + b k
  have hz : Tendsto Z F (𝓝 t) := by
    simpa only [max_self,add_zero] using (hx.max hy).add (tendsto_nhdsWithin_iff.mp hb).1
  have he : ∀ᶠ k in F, max (X k) (Y k) < Z k :=
    (tendsto_nhdsWithin_iff.mp hb).2.mono fun _ h => lt_add_of_pos_right _ h
  have h1 := peaktrans18_one ht hb hw hx hz (he.mono fun _ h => (le_max_left _ _).trans_lt h)
  have h2 := peaktrans18_one ht hb hw hy hz (he.mono fun _ h => (le_max_right _ _).trans_lt h)
  have hs := h1.sub h2
  rw [sub_zero] at hs
  apply hs.congr'
  filter_upwards with k
  ring

end Selection
