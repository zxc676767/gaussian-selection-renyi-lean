import Mix9FTC
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

noncomputable section
open Real Set
namespace Selection

structure Mix9Contact (S : Set ℝ) (f : ℝ → ℝ) (a c A D : ℝ) (T : ℝ → ℝ) : Prop where
  closed : Icc a c ⊆ S
  positive : 0 < D
  base : 0 ≤ A
  anti : Antitone T
  inside : ∀ s, T s ∈ Icc a c
  contact : ∀ s, ∀ t ∈ Icc a c, f t-(A+s*D)*t ≤ f (T s)-(A+s*D)*T s
  globalMax : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ S, f t-(A+s*D)*t ≤ f (T s)-(A+s*D)*T s

theorem mix9_select {S : Set ℝ} {f : ℝ → ℝ} {a b c A D : ℝ}
    (hf : ConcaveOn ℝ S f) (hc : ContinuousOn f S) (ha : a ∈ S) (hz : c ∈ S)
    (hab : a < b) (hbc : b < c) (hp : 0 < D) (hn : 0 ≤ A)
    (hl : A+D ≤ (f b-f a)/(b-a)) (hr : (f c-f b)/(c-b) ≤ A) :
    ∃ T : ℝ → ℝ, Mix9Contact S f a c A D T := by
  have hs : Icc a c ⊆ S := hf.1.ordConnected.out ha hz
  have hb := hs (show b ∈ Icc a c from ⟨hab.le,hbc.le⟩)
  have hac := (hab.trans hbc).le
  have h (s : ℝ) : ∃ x ∈ Icc a c, ∀ t ∈ Icc a c, f t-(A+s*D)*t ≤ f x-(A+s*D)*x := by
    obtain ⟨x,hx,he⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hac)
      ((hc.mono hs).sub (continuousOn_const.mul continuousOn_id) :
        ContinuousOn (fun t => f t-(A+s*D)*t) (Icc a c))
    exact ⟨x,hx,fun t ht => isMaxOn_iff.mp he t ht⟩
  choose T hT hm using h
  refine ⟨T,hs,hp,hn,?_,hT,hm,?_⟩
  · intro s t hst
    rcases hst.eq_or_lt with e|e
    · exact (congrArg T e).ge
    by_contra! he
    have hpos := mul_pos (mul_pos (sub_pos.mpr e) hp) (sub_pos.mpr he)
    linarith only [hpos,hm t _ (hT s),hm s _ (hT t)]
  intro s hss t ht
  rcases lt_or_ge t a with e|e
  · have hq : A+s*D ≤ (f a-f t)/(a-t) := by
      apply le_trans _ (hf.slope_anti_adjacent ht hb e hab)
      exact le_trans (by nlinarith only [hss.2,hp]) hl
    apply le_trans _ (hm s a ⟨le_rfl,hac⟩)
    linarith only [(le_div_iff₀ (sub_pos.mpr e)).mp hq]
  rcases lt_or_ge c t with hct|hct
  · have hq : (f t-f c)/(t-c) ≤ A+s*D := by
      apply le_trans (hf.slope_anti_adjacent hb ht hbc hct)
      exact hr.trans (le_add_of_nonneg_right (mul_nonneg hss.1 hp.le))
    apply le_trans _ (hm s c ⟨hac,le_rfl⟩)
    linarith only [(div_le_iff₀ (sub_pos.mpr hct)).mp hq]
  exact hm s t ⟨e,hct⟩

end Selection
