import Orbit12Transport

/-! One new column per dimension suffices, by max recursion.
This identity holds also at a zero increment and at every tie. -/
noncomputable section
open Real Set
namespace Selection

variable {n d k : ℕ} [NeZero n] {w : ℝ}

theorem orbit12_update [NeZero d] (hk : 0 < k) (hkd : k ≤ d) (hdn : d ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) :
    orbit12Cut n k w = max (orbit12Cut d k w) (orbit12Cut n d w) := by
  letI : NeZero k := ⟨hk.ne'⟩
  have hd := hk.trans_le hkd
  have hn := hkd.trans hdn
  have hw' := orbit12_width_bound hk hkd hw
  rw [orbit12_top_uniform] at hw'
  have hiff (α : ℝ) (ha : 1 < α) :
      α < orbit12Cut n k w ↔ α < max (orbit12Cut d k w) (orbit12Cut n d w) := by
    rw [lt_max_iff,←orbit12_low_strict ha hn hw,←orbit12_low_strict ha hkd hw,
      ←orbit12_low_strict ha hdn hw']
    have h₁ := orbit12_low_value ha hkd hw
    have h₂ := orbit12_low_value ha hdn hw'
    constructor
    · intro h
      rcases h₁.eq_or_lt with he|he
      · exact Or.inr (he.symm.trans_lt h)
      exact Or.inl he
    rintro (h|h)
    · exact h.trans_le h₂
    exact h₁.trans_lt h
  have hl := (orbit12_cut_bounds hk hn hw.2).1
  have hr : 1 ≤ max (orbit12Cut d k w) (orbit12Cut n d w) :=
    (orbit12_cut_bounds hk hkd hw.2).1.trans (le_max_left _ _)
  apply le_antisymm
  · by_contra! h
    obtain ⟨α,ha,hb⟩ := exists_between h
    exact ha.asymm ((hiff α (hr.trans_lt ha)).mp hb)
  by_contra! h
  obtain ⟨α,ha,hb⟩ := exists_between h
  exact ha.asymm ((hiff α (hl.trans_lt ha)).mpr hb)

theorem orbit12_self [NeZero k] (hk : 0 < k) (hw : w ∈ Icc 0 (orbit11UniformWidth k)) :
    orbit12Cut k k w = 1 := by
  have hl := (orbit12_cut_bounds hk (le_refl k) hw.2).1
  refine (hl.eq_or_lt.resolve_right ?_).symm
  intro h
  obtain ⟨p,_,hc⟩ := (orbit12_cut_big hk (le_refl k) hw h).mpr le_rfl
  exact (show k < (positiveSupport p).card from hc).not_le
    (by simpa using (positiveSupport p).card_le_univ)

end Selection
