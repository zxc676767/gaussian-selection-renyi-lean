import Run18PhaseRemoveRegular

/-! Simultaneous continuous representatives of the phase and the weighted density on the entire open arc. Their values agree with the given formulas off the stationary set. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g W : ℝ → ℝ} {a x : ℝ} {upper : Bool}
open MeasureTheory

theorem phaseremove18_result (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hg : ContDiff ℝ 1 g) :
    let R := phasearc18R (phasechart18F k l m α h)
    let K := phasemoment18K k l m α h g
    ContinuousOn (phaseremove18Fill R) (Ioo 0 1) ∧
    ContinuousOn (phaseremove18Fill K) (Ioo 0 1) ∧
    (∀ t ∈ Ioo (0:ℝ) 1, ¬ Orbit11Root k l m α h t →
      phaseremove18Fill R t = R t ∧ phaseremove18Fill K t = K t) ∧
    (∀ t, Orbit11Root k l m α h t →
      ∃ r : ℕ, ∃ G : ℝ → ℝ, AnalyticAt ℝ G t ∧ G t ≠ 0 ∧
        (phasechart18F k l m α h =ᶠ[𝓝 t] (fun x => (x-t)^(r+1) * G x)) ∧
        phaseremove18Fill R t = 1 / (π * ((r+1 : ℕ) : ℝ)) ∧
        phaseremove18Fill K t = g (orbit11Track k l m α h t) / (π * ((r+1 : ℕ) : ℝ))) := by
  intro R K
  have hs := rootfin18_result (k:=k) (l:=l) (m:=m) ha hr h
  have hreg (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hn : ¬ Orbit11Root k l m α h t) :
      ContinuousAt R t ∧ ContinuousAt K t := by
    have hz : phasechart18F k l m α h t ≠ 0 := by
      intro h0
      have he : t ∈ rootdepth18Set (phasechart18F k l m α h) 0 1 := ⟨ht,h0⟩
      rw [phasechart18_set ha hk hl hm lo hi] at he
      exact hn he
    exact phaseremove18_regular (phasechart18_interior ha hk hl hm lo hi t ht) hz
      (phasewidth18_interior ha hk hl hm lo hi t ht) hg
  obtain ⟨hc,he⟩ := phaseremove18_fill hs (fun t ht hn => (hreg t ht hn).1) (by
    intro t ht
    obtain ⟨_,_,_,_,_,hr',_⟩ := phaseremove18_weight ha hr hl ht
    exact ⟨_,hr'⟩)
  obtain ⟨hd,hf⟩ := phaseremove18_fill hs (fun t ht hn => (hreg t ht hn).2) (by
    intro t ht
    obtain ⟨_,_,_,_,_,_,hk'⟩ := phaseremove18_weight ha hr hl ht
    exact ⟨_,hk' g hg⟩)
  refine ⟨hc,hd,fun t ht hn => ⟨he t ht hn,hf t ht hn⟩,?_⟩
  intro t ht
  obtain ⟨r,G,hG,hn,hp,hr',hk'⟩ := phaseremove18_weight ha hr hl ht
  exact ⟨r,G,hG,hn,hp,hr'.limUnder_eq,(hk' g hg).limUnder_eq⟩

end Selection
