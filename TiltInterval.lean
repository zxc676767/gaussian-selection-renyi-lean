import LongWindow
import MillsShift

/-! Signed comparison on the line. The positive set need only be an interval.
The two tests force the interval to be bounded at both ends. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace Selection

theorem tilt_bounds {F L W : ℝ → ℝ} (hF : Integrable F)
    (hL : Integrable (fun t => F t * L t)) (hW : Integrable (fun t => F t * W t))
    (hm : (∫ t, F t) = 0) (hmL : (∫ t, F t * L t) < 0)
    (hmW : 0 < ∫ t, F t * W t)
    (hl : Monotone L) (hw : Monotone W)
    (hi : ∀ a b c : ℝ, a < b → b < c → 0 < F a → 0 < F c → 0 ≤ F b)
    :
    ∃ a b, a ≤ b ∧ (∀ t, t < a → F t ≤ 0) ∧ (∀ t, b < t → F t ≤ 0) ∧
      ∀ t, a < t → t < b → 0 ≤ F t := by
  let S := {t | 0 < F t}
  have hne : S.Nonempty := by
    by_contra hn
    have h (t : ℝ) : F t ≤ 0 := le_of_not_gt fun e => hn ⟨t,e⟩
    have ha := (integral_eq_zero_iff_of_nonneg (fun t => neg_nonneg.mpr (h t)) hF.neg).mp (by
      change (∫ t, - F t) = 0
      rw [integral_neg,hm,neg_zero])
    have ha' : ∀ᵐ t ∂volume, F t = 0 := by
      filter_upwards [ha] with t ht
      exact neg_eq_zero.mp ht
    have ha := ha'
    apply hmW.ne
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [ha] with t ht
    simp [ht]
  have hn : ∃ t, F t < 0 := by
    by_contra! h
    have ha := (integral_eq_zero_iff_of_nonneg h hF).mp hm
    apply hmW.ne
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [ha] with t ht
    simp [ht]
  obtain ⟨v,hv⟩ := hn
  have hdis (r s : ℝ) (hr : r ∈ S) (hs' : s ∈ S) (hrv : r < v) (hvs : v < s) :
      False := (not_le_of_gt hv) (hi r v s hrv hvs hr hs')
  have hu : BddAbove S := by
    by_contra h
    have hb : BddBelow S := by
      refine ⟨v,fun r hr => le_of_not_gt fun hrv => ?_⟩
      obtain ⟨s,hs',hvs⟩ := not_bddAbove_iff.mp h v
      exact hdis r s hr hs' hrv hvs
    let a := sInf S
    have hpt (t : ℝ) : F t * L a ≤ F t * L t := by
      rcases lt_trichotomy t a with e|e|e
      · exact mul_le_mul_of_nonpos_left (hl e.le)
          (le_of_not_gt fun ht => e.not_le (csInf_le hb (show t ∈ S from ht)))
      · rw [e]
      obtain ⟨r,hr,hrt⟩ := exists_lt_of_csInf_lt hne e
      obtain ⟨s,hs',hts⟩ := not_bddAbove_iff.mp h t
      exact mul_le_mul_of_nonneg_left (hl e.le) (hi r t s hrt hts hr hs')
    have hh := integral_mono (hF.mul_const (L a)) hL hpt
    rw [integral_mul_right,hm,zero_mul] at hh
    exact hmL.not_le hh
  have hb : BddBelow S := by
    by_contra h
    let b := sSup S
    have hpt (t : ℝ) : F t * W t ≤ F t * W b := by
      rcases lt_trichotomy t b with e|e|e
      · obtain ⟨r,hr,hrt⟩ := not_bddBelow_iff.mp h t
        obtain ⟨s,hs',hts⟩ := exists_lt_of_lt_csSup hne e
        exact mul_le_mul_of_nonneg_left (hw e.le) (hi r t s hrt hts hr hs')
      · rw [e]
      exact mul_le_mul_of_nonpos_left (hw e.le)
        (le_of_not_gt fun ht => e.not_le (le_csSup hu (show t ∈ S from ht)))
    have hh := integral_mono hW (hF.mul_const (W b)) hpt
    rw [integral_mul_right,hm,zero_mul] at hh
    exact hmW.not_le hh
  obtain ⟨v',hv'⟩ := hne
  refine ⟨sInf S,sSup S,(csInf_le hb hv').trans (le_csSup hu hv'),
    fun t ht => le_of_not_gt fun hh => ht.not_le (csInf_le hb (show t ∈ S from hh)),
    fun t ht => le_of_not_gt fun hh => ht.not_le (le_csSup hu (show t ∈ S from hh)),?_⟩
  intro t ht ht'
  obtain ⟨r,hr,hrt⟩ := exists_lt_of_csInf_lt ⟨v',hv'⟩ ht
  obtain ⟨s,hs',hts⟩ := exists_lt_of_lt_csSup ⟨v',hv'⟩ ht'
  exact hi r t s hrt hts hr hs'

end Selection
