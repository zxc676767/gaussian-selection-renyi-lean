import Run18AtlasBase
import List12One

/-! Finite range of dimensions. An exceptional winning support is
already visible at the moment it is added as a new label. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {b : ℝ} {k : ℕ}

theorem atlas18_test (hk : 1 ≤ k) :
    k+1 ∈ atlas18Set b ↔
      ∃ h ∈ Ioc (0:ℝ) (log (k:ℝ)), List12Win (k+1) (1+b) h (k+1) := by
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  constructor
  · rintro (hc|⟨n,h,hw,hl⟩)
    · omega
    have ht := Nat.ceil_le.mp (show ⌈exp h⌉₊ ≤ k by omega)
    have he := (le_log_iff_exp_le hk').mpr ht
    have hp : 0 < h := by
      rcases hw.1.2.2 with e|⟨p,_⟩
      · rw [e]
        exact log_pos (by exact_mod_cast (show 1 < k+1 by omega))
      exact p
    exact ⟨h,⟨hp,he⟩,hw.1.change le_rfl,fun s hs =>
      hw.2 s (hs.change (hs.2.1.trans hw.1.2.1))⟩
  rintro ⟨h,hh,hw⟩
  exact Or.inr ⟨k+1,h,hw,Nat.lt_succ_of_le
    (Nat.ceil_le.mpr ((le_log_iff_exp_le hk').mp hh.2))⟩

theorem atlas18_finite_test (hb : 0 < b) :
    k+1 ∈ atlas18Set b ↔ k = 0 ∨ k < atlas18K b ∧
      ∃ h ∈ Ioc (0:ℝ) (log (k:ℝ)), List12Win (k+1) (1+b) h (k+1) := by
  by_cases he : k = 0
  · exact iff_of_true (Or.inl (by omega)) (Or.inl he)
  have ht := atlas18_test (b := b) (show 1 ≤ k by omega)
  constructor
  · intro h
    exact Or.inr ⟨((atlas18_greatest hb).2 h).trans
      ((atlas18_bounds hb).2.1.trans (atlas18_bounds hb).2.2),ht.mp h⟩
  exact fun h => ht.mpr (h.resolve_left he).2

end Selection
