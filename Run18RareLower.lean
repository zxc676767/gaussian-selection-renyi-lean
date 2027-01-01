import Run18RareDistribution
import Run18RarePrice
import Run18FloorRough

/-! Lower error proportional to the mass of the entire residual row. -/
noncomputable section
open Real Set MeasureTheory
namespace Selection

variable {n : ℕ} [NeZero n] {i : Fin n} {r : Fin n → Fin n} {p : Fin n → ℝ} {c : ℝ}

theorem Rare18Erase.mean (s : Rare18Erase i r) (hn : 2 < n) (a : Fin n → ℝ) :
    barrier18K (n-1)-5+value18A i a ≤ mix18Mean r a := by
  have hm : 1 < n-1 := by omega
  have hk := floor18_K hm
  have hp := zero_lt_one.trans_le hk
  have hl := s.loss (by omega) a (value18L (barrier18K (n-1)))
  have h := hl.trans (one_div_le_one_div_of_le (mul_pos value18_constant hp)
    (value18_hazard hm))
  rw [div_mul_eq_div_div,value18_size.2] at h
  have hh := h.trans ((div_le_self (sqrt_nonneg _) hk).trans floor18_normal.1)
  have hu := (value18_diff hk).2.trans ((div_le_iff₀ hp).mpr
    (by linarith only [log_le_sub_one_of_pos hp]) : _ ≤ (2:ℝ))
  linarith only [hh,hu]

theorem Floor18Atom.rare18_lower (s : Floor18Atom p i c) (hn : 2 < n) :
    (1-p i)*(barrier18K (n-1)-5) + bin18G (p i) ≤ gaussianWidth p := by
  obtain ⟨r,hr⟩ := rare18_erase (show 1 < n by omega) i
  have hb := (s.mass (by omega)).1
  obtain ⟨a,ha⟩ := mix18_price s.law (show Active p id from ⟨s.pos,fun _ _ => rfl⟩)
  rw [ha,s.charge (by omega) a]
  change _ ≤ (∫ x, bin18Max a x ∂gaussianSpace n) - _
  linarith only [hr.price a hb,
    mul_le_mul_of_nonneg_left (hr.mean hn a) (sub_nonneg.mpr hb.2.le)]

end Selection
