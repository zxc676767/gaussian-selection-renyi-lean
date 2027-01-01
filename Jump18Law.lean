import Jump18Support
import Rank8Copy
import Rank8Width

/-! In the old entropy range the entire minimizing family is unchanged
up to insertion of zeros and relabeling. -/
noncomputable section
open Real Set
namespace Selection

variable {n d : ℕ} [NeZero n] [NeZero d] {a α h : ℝ}
  {p : Fin n → ℝ} {q : Fin d → ℝ}

theorem jump18_value (ha : 1 < a) (hh : a ≤ α) (hc : cut18Dim a ≤ d)
    (hd : d ≤ n) (hx : h ∈ Icc 0 (log n)) (hl : h ≤ log d) :
    orbit11Answer false n α h = orbit11Answer false d α h := by
  obtain ⟨r,hr⟩ := jump18_exists (ha.trans_le hh) hx
  exact (hr.value (ha.trans_le hh)).symm.trans
    (((jump18_wins ha hh hc hd hx hl).mp hr).value (ha.trans_le hh))

theorem jump18_transfer (ha : 1 < a) (hh : a ≤ α) (hc : cut18Dim a ≤ d)
    (hd : d ≤ n) (hx : h ∈ Icc 0 (log n)) (hl : h ≤ log d)
    (hp : Law p) (hq : Law q) (hs : SameMasses p q) :
    List12RawMin α h p ↔ List12RawMin α h q := by
  have hα := ha.trans_le hh
  have hv := jump18_value ha hh hc hd hx hl
  have hw := hs.width_eq hp hq
  have he := hs.entropy_eq hp hq hα
  constructor
  · rintro ⟨_,he',hm⟩
    have heq := he.symm.trans he'
    exact ⟨hq,heq,(orbit11_min_test hα hq heq).mpr
      (hw.symm.trans (((orbit11_min_test hα hp he').mp hm).trans hv))⟩
  rintro ⟨_,he',hm⟩
  have hep := he.trans he'
  exact ⟨hp,hep,(orbit11_min_test hα hp hep).mpr
    (hw.trans (((orbit11_min_test hα hq he').mp hm).trans hv.symm))⟩

theorem jump18_laws (ha : 1 < a) (hh : a ≤ α) (hc : cut18Dim a ≤ d)
    (hd : d ≤ n) (hx : h ∈ Icc 0 (log n)) (hl : h ≤ log d) :
    (∀ u : Fin n → ℝ, List12RawMin α h u →
      ∃ v : Fin d → ℝ, List12RawMin α h v ∧ SameMasses u v) ∧
    (∀ v : Fin d → ℝ, List12RawMin α h v →
      ∃ u : Fin n → ℝ, List12RawMin α h u ∧ SameMasses u v) := by
  constructor
  · intro u hu
    have hr := (list12_win_iff (ha.trans_le hh)).mpr
      (show ∃ p : Fin n → ℝ, Orbit11Opt false α h p ∧
        (positiveSupport p).card = (positiveSupport u).card from ⟨u,hu,rfl⟩)
    obtain ⟨v,hv,hs⟩ := rank_copy hu.1 ((jump18_wins ha hh hc hd hx hl).mp hr).1.2.1
    exact ⟨v,(jump18_transfer ha hh hc hd hx hl hu.1 hv hs).mp hu,hs⟩
  intro v hv
  have hb : (positiveSupport v).card ≤ n :=
    (Finset.card_le_univ _).trans (by simpa using hd)
  obtain ⟨u,hu,hs⟩ := rank_copy hv.1 hb
  exact ⟨u,(jump18_transfer ha hh hc hd hx hl hu hv.1 hs.symm).mpr hv,hs.symm⟩

end Selection

