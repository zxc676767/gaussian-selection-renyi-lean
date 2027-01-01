import TriadMomentsBase

/-! A one-dimensional transport estimate with strict inequalities on
both tails. The measure can be arbitrary. -/
noncomputable section
open MeasureTheory Set
namespace Selection

variable {μ : Measure ℝ} {f g : ℝ → ℝ} {z : ℝ}

theorem bin18_integral {s : Set ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ x, f x ≤ g x) (hlt : ∀ x ∈ s, f x < g x) (hs : 0 < μ s) :
    (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
  have he : s ⊆ Function.support (fun x => g x-f x) := by
    intro x hx
    exact (sub_pos.mpr (hlt x hx)).ne'
  have hn : 0 ≤ (fun x => g x-f x) := fun x => sub_nonneg.mpr (hle x)
  have hp := (integral_pos_iff_support_of_nonneg hn (hg.sub hf)).mpr
    (hs.trans_le (measure_mono he))
  rw [integral_sub hg hf] at hp
  exact sub_pos.mp hp

theorem bin18_upper_pt (hf : Monotone f) (hg : StrictAnti (fun x => f x-x))
    (hz : f z ≤ z) (x : ℝ) :
    max (f x-z) 0 ≤ max (x-z) 0 ∧ (z < x → max (f x-z) 0 < max (x-z) 0) := by
  rcases le_or_gt x z with h|h
  · rw [max_eq_right (sub_nonpos.mpr ((hf h).trans hz)),max_eq_right (sub_nonpos.mpr h)]
    exact ⟨le_rfl,fun t => (t.not_le h).elim⟩
  have hh : f x - x < f z - z := hg h
  have ht : max (f x-z) 0 < max (x-z) 0 := by
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    exact max_lt (by linarith only [hh,hz]) (sub_pos.mpr h)
  exact ⟨ht.le,fun _ => ht⟩

theorem bin18_lower_pt (hf : Monotone f) (hg : StrictAnti (fun x => f x-x))
    (hz : z ≤ f z) (x : ℝ) :
    max (z-f x) 0 ≤ max (z-x) 0 ∧ (x < z → max (z-f x) 0 < max (z-x) 0) := by
  rcases le_or_gt z x with h|h
  · rw [max_eq_right (sub_nonpos.mpr (hz.trans (hf h))),max_eq_right (sub_nonpos.mpr h)]
    exact ⟨le_rfl,fun t => (t.not_le h).elim⟩
  have hh : f z - z < f x - x := hg h
  have ht : max (z-f x) 0 < max (z-x) 0 := by
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    exact max_lt (by linarith only [hh,hz]) (sub_pos.mpr h)
  exact ⟨ht.le,fun _ => ht⟩

end Selection
