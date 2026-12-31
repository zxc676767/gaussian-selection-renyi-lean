import Quarter11Phase

noncomputable section
open Real SharpGap Set
namespace Selection
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem quarter11_phase_max_shape (ha : 1 < α) (hh : 0 < h) (hr : Quarter11Span (-30000000) 30000000) (ha1 : 1.25 ≤ α)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (∀ i, 0 < p i) ∧ rankUpper p :=
  ⟨gaussian_max_full_support hp ha hh he hm,quarter11_rank_max ha1 hr hp hh he hm⟩

theorem quarter11_phase_min_iff (ha : 1 < α) (hn : Quarter11Span (-30000000) 30000000) (ha1 : 1.25 ≤ α)
    (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔ smallEnd p := by
  refine ⟨fun hm => quarter11_rank_min ha1 hn hp he hm,fun hs => ?_⟩
  have hα := ha
  have hh := (entropy_attainable_iff (NeZero.pos n) hα h).mp ⟨p,hp,he⟩
  obtain ⟨q,_,hq,eq,_,_,hb⟩ := gaussianWidth_extrema hα hh
  have hm : IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMinOn_iff.mpr fun r hr => (hb r hr.1 hr.2).1
  obtain ⟨h2,hr⟩ := smallEnd_no_repeat hs
  obtain ⟨h3,ht⟩ := smallEnd_no_repeat (quarter11_rank_min ha1 hn hq eq hm)
  obtain ⟨σ,hσ⟩ := min_left_orbit hα hp he h2 hr hq eq h3 ht
  have hw := (congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)
  exact isMinOn_iff.mpr fun r h => hw.trans_le (isMinOn_iff.mp hm r h)

theorem quarter11_phase_min_P (ha : 1 < α) (hn : Quarter11Span (-30000000) 30000000) (ha1 : 1.25 ≤ α)
    (hh : h ∈ Icc 0 (log n)) :
    ∃ P : Fin n → ℝ, Law P ∧ entropy α P = h ∧ Antitone P ∧
      (positiveSupport P).card = ⌈exp h⌉₊ ∧
      (TwoPattern P ⌈exp h⌉₊ 0 ∨ TwoPattern P (⌈exp h⌉₊-1) 1) ∧
      IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} P ∧
      ∀ q : Fin n → ℝ,
        (Law q ∧ entropy α q = h ∧ IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q) ↔
          ∃ σ : Equiv.Perm (Fin n), q = P ∘ σ := by
  have hα := ha
  obtain ⟨P,hP,hE,hs,ht,ho⟩ := smallEnd_orbit (NeZero.pos n) hα hh
  obtain ⟨h2,hr⟩ := smallEnd_no_repeat hs
  obtain ⟨hN,hL⟩ := min_left_label hα hP hE h2 hr
  have hm := (quarter11_phase_min_iff ha hn ha1 hP hE).mpr hs
  refine ⟨P,hP,hE,ht,hN,hL,hm,?_⟩
  intro q
  constructor
  · rintro ⟨hq,he,hmin⟩
    exact ho q hq he (quarter11_rank_min ha1 hn hq he hmin)
  rintro ⟨σ,rfl⟩
  exact ⟨law_permute hP σ,(entropy_permute α P σ).trans hE,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm P σ).trans_le (isMinOn_iff.mp hm r h)⟩

theorem quarter11_phase_max_iff (ha : 1 < α) (hh : 0 < h) (hr : Quarter11Span (-30000000) 30000000) (ha1 : 1.25 ≤ α)
    (hp : Law p) (he : entropy α p = h) :
    IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔ (∀ i, 0 < p i) ∧ rankUpper p := by
  refine ⟨quarter11_phase_max_shape ha hh hr ha1 hp he,fun hs => ?_⟩
  have hl := (entropy_attainable_iff (NeZero.pos n) ha h).mp ⟨p,hp,he⟩
  obtain ⟨_,q,_,_,hq,eq,hb⟩ := gaussianWidth_extrema ha hl
  have hm : IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMaxOn_iff.mpr fun r h => (hb r h.1 h.2).2
  obtain ⟨hf,h2,hu⟩ := quarter11_phase_max_shape ha hh hr ha1 hq eq hm
  obtain ⟨σ,hσ⟩ := near_orbit_hi ha hp hq (he.trans eq.symm) hs.1 hf hs.2.1 h2 hs.2.2 hu
  have hw := (congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)
  exact isMaxOn_iff.mpr fun r h => (isMaxOn_iff.mp hm r h).trans_eq hw.symm

theorem quarter11_phase_max_Q (ha : 1 < α) (hh : 0 < h) (hu : h < log n) (hr : Quarter11Span (-30000000) 30000000) (ha1 : 1.25 ≤ α) :
    ∃ Q ∈ fullList n α h, TwoPattern Q 1 (n-1) ∧
      ∀ p : Fin n → ℝ,
        (Law p ∧ entropy α p = h ∧ IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p) ↔
          ∃ σ : Equiv.Perm (Fin n), p = Q ∘ σ := by
  obtain ⟨Q,hQ,hT,ho⟩ := gaussian_Q_orbit ha hh hu
  have hmain (p : Fin n → ℝ) (hp : Law p) (he : entropy α p = h)
      (hm : IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p) :
      ∃ σ : Equiv.Perm (Fin n), p = Q ∘ σ := by
    obtain ⟨hf,h2,ht⟩ := quarter11_phase_max_shape ha hh hr ha1 hp he hm
    obtain ⟨k,l,_,_,_,h1,hk⟩ :=
      near_orbit_pattern true ha hp hf h2 (he.trans_lt hu).ne ht
    have h1' : k = 1 := h1
    exact ho p hp he hm ⟨l,h1' ▸ hk⟩
  obtain ⟨_,q,_,_,hq,eq,hb⟩ := gaussianWidth_extrema (n := n) ha (h := h) ⟨hh.le,hu.le⟩
  obtain ⟨τ,rfl⟩ := hmain q hq eq (isMaxOn_iff.mpr fun r h => (hb r h.1 h.2).2)
  refine ⟨Q,hQ,hT,fun p => ⟨fun ⟨hp,he,hm⟩ => hmain p hp he hm,?_⟩⟩
  rintro ⟨σ,rfl⟩
  have hp : Law Q := by simpa [Function.comp_def] using law_permute hq τ.symm
  exact ⟨law_permute hp σ,(entropy_permute α Q σ).trans ((entropy_permute α Q τ).symm.trans eq),
    isMaxOn_iff.mpr fun r h => (hb r h.1 h.2).2.trans_eq
      ((gaussianWidth_perm Q τ).trans (gaussianWidth_perm Q σ).symm)⟩

end Selection
