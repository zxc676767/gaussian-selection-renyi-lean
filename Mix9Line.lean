import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Equality of consecutive secants forces a common line on an arbitrary
subset of the reals. No interval or endpoint assumption is needed. -/
namespace Selection

theorem mix9_line {S : Set ℝ} {f : ℝ → ℝ} (hm : MonotoneOn f S)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (f c-f b)/(c-b) = (f b-f a)/(b-a)) :
    ∃ k d : ℝ, 0 ≤ k ∧ ∀ z ∈ S, f z = k*z+d := by
  by_cases hp : ∃ a ∈ S, ∃ b ∈ S, a < b
  · obtain ⟨a,ha,b,hb,hab⟩ := hp
    let k := (f b-f a)/(b-a)
    have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr (hm ha hb hab.le)) (sub_nonneg.mpr hab.le)
    have he : k*(b-a) = f b-f a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
    refine ⟨k,f a-k*a,hk,?_⟩
    intro z hz
    rcases lt_trichotomy z a with hza|hza|haz
    · have hq : k = (f a-f z)/(a-z) := h z hz a ha b hb hza hab
      linarith only [(eq_div_iff (sub_pos.mpr hza).ne').mp hq]
    · rw [hza]
      ring
    rcases lt_trichotomy z b with hzb|hzb|hbz
    · let q := (f z-f a)/(z-a)
      have hl : q*(z-a) = f z-f a := div_mul_cancel₀ _ (sub_pos.mpr haz).ne'
      have hr : q = (f b-f z)/(b-z) := (h a ha z hz b hb haz hzb).symm
      have hq : q = k := by
        apply (eq_div_iff (sub_pos.mpr hab).ne').mpr
        linarith only [hl,(eq_div_iff (sub_pos.mpr hzb).ne').mp hr]
      rw [hq] at hl
      linarith only [hl]
    · rw [hzb]
      linarith only [he]
    have hq : (f z-f b)/(z-b) = k := h a ha b hb z hz hab hbz
    linarith only [he,(div_eq_iff (sub_pos.mpr hbz).ne').mp hq]
  rcases S.eq_empty_or_nonempty with hS|⟨a,ha⟩
  · exact ⟨0,0,le_rfl,by simp [hS]⟩
  refine ⟨0,f a,le_rfl,?_⟩
  intro z hz
  have he : z = a := le_antisymm
    (le_of_not_gt (fun hza => hp ⟨a,ha,z,hz,hza⟩))
    (le_of_not_gt (fun haz => hp ⟨z,hz,a,ha,haz⟩))
  simp [he]

end Selection
