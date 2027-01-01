import Jump18Support

/-! Preserve the reversal relation on actual entropy pairs, not only
its nonemptiness. This applies to either convention at ties. -/
noncomputable section
open Set Real
namespace Selection

variable {n d r s : ℕ} [NeZero n] [NeZero d] {a α x y : ℝ}

theorem jump18_order (ha : 1 < a) (hh : a ≤ α) (hc : cut18Dim a ≤ d)
    (hx : List12Win n α x r) (hy : List12Win n α y s)
    (hxy : x ≤ y) (hr : s < r) :
    y ≤ log d := by
  obtain ⟨_,hr'⟩ := jump18_dichotomy ha hh hc hx
  have hs := (jump18_dichotomy ha hh hc hy).1
  have he : ⌈exp x⌉₊ ≤ ⌈exp y⌉₊ := Nat.ceil_mono (exp_le_exp.mpr hxy)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  exact (le_log_iff_exp_le hd').mpr (Nat.ceil_le.mp (by omega))

theorem jump18_pair (strict : Bool) (ha : 1 < a) (hh : a ≤ α) (hc : cut18Dim a ≤ d)
    (hd : d ≤ n) (hx : x ∈ Icc 0 (log n)) (hy : y ∈ Icc 0 (log n)) (hxy : x < y) :
    List12RawPair strict n α x y ↔ y ≤ log d ∧ List12RawPair strict d α x y := by
  have hα := ha.trans_le hh
  rw [←list12_raw_pair strict hα,←list12_raw_pair strict hα]
  by_cases hl : y ≤ log d
  · rw [and_iff_right hl]
    unfold Orbit12Pair
    simp only [jump18_wins ha hh hc hd hx (hxy.le.trans hl),jump18_wins ha hh hc hd hy hl]
  rw [iff_false_intro hl,false_and,iff_false]
  cases strict
  · change ¬ ∃ r s, List12Win n α x r ∧ List12Win n α y s ∧ s < r
    rintro ⟨r,s,hr,hs,h⟩
    exact hl (jump18_order ha hh hc hr hs hxy.le h)
  intro h
  obtain ⟨r,hr⟩ := jump18_exists hα hx
  obtain ⟨s,hs⟩ := jump18_exists hα hy
  exact hl (jump18_order ha hh hc hr hs hxy.le (h r s hr hs))

end Selection

