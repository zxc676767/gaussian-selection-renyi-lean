import Run18EnvelopeSteps

/-! The first order threshold in the inverse diagram is the sharp
global minimal-support threshold. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {b : ℝ}

theorem envelope18_minimal (hb : 0 < b) :
    Cut18Minimal (1+b) ↔ atlas18Base b = 1 := by
  have ha : 1 < 1+b := by linarith only [hb]
  constructor
  · intro h
    rcases (atlas18_greatest hb).1 with he|⟨n,x,hw,hx⟩
    · exact he
    letI : NeZero n := ⟨by have := hw.1.1;have := hw.1.2.1;omega⟩
    obtain ⟨p,ho,hr⟩ := (list12_win_iff ha).mp hw
    exact False.elim (hx.ne ((h _ _ _ ho).symm.trans hr))
  intro he n hz x p hp
  have hw := (list12_win_iff ha).mpr
    (show ∃ q : Fin n → ℝ, Orbit11Opt false (1+b) x q ∧
      (positiveSupport q).card = (positiveSupport p).card from ⟨p,hp,rfl⟩)
  obtain ⟨hl,hs⟩ := atlas18_dichotomy hb he.le hw
  rcases hs with hx|hx
  · exact hx
  have ht : 0 < ⌈exp x⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  omega

theorem envelope18_identify (hb : 0 < b) :
    Cut18Minimal (1+b) ↔ envelope18Tail 2 < b :=
  (envelope18_minimal hb).trans (envelope18_first hb)

theorem envelope18_global :
    Cut18Bounds (1 + envelope18Tail 2) ∧
      ∃ j ≥ 2, ∃ w ∈ Icc 0 (orbit11UniformWidth j),
        orbit12Cut (j+1) j w = 1 + envelope18Tail 2 := by
  obtain ⟨k,hk,he,_⟩ := envelope18_max (d := 2) le_rfl
  have hl := (Finset.mem_Ico.mp hk).1
  obtain ⟨w,hw,hm,_⟩ := envelope18_peak hl
  refine ⟨?_,k,hl,w,hw,by rw [he,hm]⟩
  obtain ⟨_,_,_,_,c,_,_,hc',hh⟩ := cut18_exact
  have hp := envelope18_lower (d := 2) le_rfl
  have ht : c ≤ 1+envelope18Tail 2 := by
    by_contra! h
    have hc₁ : 1 < c := (lt_add_of_pos_right 1 hp).trans h
    have hb := (envelope18_identify (sub_pos.mpr hc₁)).mpr (by linarith only [h])
    rw [show 1+(c-1) = c by ring] at hb
    exact (lt_irrefl _) (((hh _ hc₁).1).mp hb)
  exact fun n _ j hj hn u hu => (hc' n j hj hn u hu).trans ht

end Selection
