import Run18SecantBase

/-! Shifting just one endpoint costs at most the curvature bound times the length of that shift. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x y z t m D L δ ε : ℝ} {A B U V : ℝ → ℝ} {s : Set ℝ}
variable {ι : Type*} {F : Filter ι}

theorem sec18_extend (hx : x < y) (hy : y < z)
    (hb : sec18S V y z - sec18S V x y ≤ D*(z-x)) :
    sec18S V x z - D*(z-y) ≤ sec18S V x y ∧
      sec18S V y z ≤ sec18S V x z + D*(y-x) := by
  have hp := sub_pos.mpr (hx.trans hy)
  have he := sec18_mix V hx hy
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [he,mul_le_mul_of_nonneg_left hb (sub_pos.mpr hy).le]
  apply le_of_mul_le_mul_left _ hp
  linarith only [he,mul_le_mul_of_nonneg_left hb (sub_pos.mpr hx).le]

theorem sec18_above (hδ : 0 < δ) (h : δ ≤ y-x) (he : 0 ≤ ε)
    (hx : U x - V x ≤ ε*δ) (hy : V y ≤ U y) :
    sec18S V x y ≤ sec18S U x y + ε := by
  rw [sec18S,sec18S,← sub_le_iff_le_add',← sub_div,div_le_iff₀ (hδ.trans_le h)]
  linarith only [hx,hy,mul_le_mul_of_nonneg_left h he]

theorem sec18_below (hδ : 0 < δ) (h : δ ≤ y-x) (he : 0 ≤ ε)
    (hx : V x ≤ U x) (hy : U y - V y ≤ ε*δ) :
    sec18S U x y - ε ≤ sec18S V x y := by
  rw [sub_le_comm,sec18S,sec18S,← sub_div,div_le_iff₀ (hδ.trans_le h)]
  linarith only [hx,hy,mul_le_mul_of_nonneg_left h he]

end Selection
