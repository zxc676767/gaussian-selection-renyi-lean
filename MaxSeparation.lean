import RenyiLaw
import Mathlib.Tactic.Ring

/-! A supporting affine price for a one-sided linear constraint.
The two strict feasible witnesses ensure the multiplier is finite and positive. -/
namespace Selection

theorem max_separation_slopes {n : ℕ} {p q r : Fin n → ℝ}
    {A W : (Fin n → ℝ) → ℝ} (hc : ConcaveOn ℝ {q | Law q} W)
    (hm : ∀ q, Law q → A p ≤ A q → W q ≤ W p)
    (hf : ∀ q r : Fin n → ℝ, ∀ a b : ℝ, a+b=1 →
      A (a • q + b • r) = a*A q + b*A r)
    (hq : Law q) (hr : Law r) (hq' : A q < A p) (hr' : A p < A r) :
    (W q - W p) / (A p - A q) ≤ (W p - W r) / (A r - A p) := by
  let a := (A r - A p) / (A r - A q)
  let b := (A p - A q) / (A r - A q)
  have hD := sub_pos.mpr (hq'.trans hr')
  have ha : 0 < a := div_pos (sub_pos.mpr hr') hD
  have hb : 0 < b := div_pos (sub_pos.mpr hq') hD
  have hab : a + b = 1 := by
    unfold a b
    rw [← add_div, div_eq_one_iff_eq hD.ne']
    ring
  have he : A (a • q + b • r) = A p := by
    rw [hf q r a b hab]
    unfold a b
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD.ne']
    ring
  have hmix : Law (a • q + b • r) := hc.1 hq hr ha.le hb.le hab
  have hs := (hc.2 hq hr ha.le hb.le hab).trans (hm _ hmix he.ge)
  change a * W q + b * W r ≤ W p at hs
  unfold a b at hs
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hD] at hs
  rw [div_le_div_iff₀ (sub_pos.mpr hq') (sub_pos.mpr hr')]
  linarith

theorem max_separation {n : ℕ} {p : Fin n → ℝ} {A W : (Fin n → ℝ) → ℝ}
    (hp : Law p) (hc : ConcaveOn ℝ {q | Law q} W)
    (hm : ∀ q, Law q → A p ≤ A q → W q ≤ W p)
    (hf : ∀ q r : Fin n → ℝ, ∀ a b : ℝ, a+b=1 →
      A (a • q + b • r) = a*A q + b*A r)
    (hlo : ∃ q, Law q ∧ W p < W q) (hhi : ∃ r, Law r ∧ A p < A r) :
    ∃ T : ℝ, 0 < T ∧ ∀ q, Law q → W q + T*A q ≤ W p + T*A p := by
  let S := {t : ℝ | ∃ q, Law q ∧ A q < A p ∧ t = (W q - W p) / (A p - A q)}
  have hub {r} (hr : Law r) (hr' : A p < A r) :
      ∀ t ∈ S, t ≤ (W p - W r) / (A r - A p) := by
    rintro _ ⟨q, hq, hq', rfl⟩
    exact max_separation_slopes hc hm hf hq hr hq' hr'
  obtain ⟨r, hr, hr'⟩ := hhi
  have hbd : BddAbove S := ⟨_, hub hr hr'⟩
  obtain ⟨u, hu, hu'⟩ := hlo
  have hua : A u < A p := lt_of_not_ge fun h => not_le_of_gt hu' (hm u hu h)
  have hmem : (W u - W p) / (A p - A u) ∈ S := ⟨u, hu, hua, rfl⟩
  have hpos := (div_pos (sub_pos.mpr hu') (sub_pos.mpr hua)).trans_le (le_csSup hbd hmem)
  refine ⟨sSup S, hpos, ?_⟩
  intro q hq
  rcases lt_trichotomy (A q) (A p) with hlt | he | hgt
  · have hl : (W q - W p) / (A p - A q) ≤ sSup S := le_csSup hbd ⟨q, hq, hlt, rfl⟩
    rw [div_le_iff₀ (sub_pos.mpr hlt)] at hl
    linarith
  · rw [he]
    exact add_le_add ((hm q hq he.ge).trans (hm p hp le_rfl)) le_rfl
  · have hl := csSup_le (show S.Nonempty from ⟨_, hmem⟩) (hub hq hgt)
    rw [le_div_iff₀ (sub_pos.mpr hgt)] at hl
    linarith

end Selection
