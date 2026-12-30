import RepeatSlope
import RepeatLabel
import RepeatSplit

/-! All finite dimensions, including the uniform endpoints. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.local_small_end (hs : PriceSolution α h p c) (ha : 24/17 ≤ α)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    smallEnd p := by
  obtain ⟨T,η,hT,hc⟩ := hs.price
  have he := fun l (hl : l ∈ positiveSupport p) => (hc l (mem_positiveSupport.mp hl)).2
  apply smallEnd_of_no_repeat hs.law (hs.two_strong ha)
  intro i j k hi hij hji hk
  exact (not_le_of_gt (hs.small_slope ha hi hk hT he))
    (hs.repeated_min (by linarith) hi hij hji hk hm he)

theorem gaussian_strong_min_shape (ha : 24/17 ≤ α) (hp : Law p)
    (he : entropy α p = h) (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    smallEnd p := by
  obtain ⟨v,hs⟩ := min_solution (by linarith : 1 < α) hp he hm
  apply hs.local_small_end ha
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

theorem gaussian_strong_min_iff (ha : 24/17 ≤ α) (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔ smallEnd p := by
  refine ⟨gaussian_strong_min_shape ha hp he,fun hs => ?_⟩
  have hα : 1 < α := by linarith
  have hh := (entropy_attainable_iff (NeZero.pos n) hα h).mp ⟨p,hp,he⟩
  obtain ⟨q,_,hq,eq,_,_,hb⟩ := gaussianWidth_extrema hα hh
  have hm : IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMinOn_iff.mpr fun r hr => (hb r hr.1 hr.2).1
  obtain ⟨h2,hr⟩ := smallEnd_no_repeat hs
  obtain ⟨h3,ht⟩ := smallEnd_no_repeat (gaussian_strong_min_shape ha hq eq hm)
  obtain ⟨σ,hσ⟩ := min_left_orbit hα hp he h2 hr hq eq h3 ht
  have hw := (congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)
  exact isMinOn_iff.mpr fun r h => hw.trans_le (isMinOn_iff.mp hm r h)

theorem gaussian_strong_P (ha : 24/17 ≤ α) (hh : h ∈ Icc 0 (log n)) :
    ∃ P : Fin n → ℝ, Law P ∧ entropy α P = h ∧ Antitone P ∧
      (positiveSupport P).card = ⌈exp h⌉₊ ∧
      (TwoPattern P ⌈exp h⌉₊ 0 ∨ TwoPattern P (⌈exp h⌉₊-1) 1) ∧
      IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} P ∧
      ∀ q : Fin n → ℝ,
        (Law q ∧ entropy α q = h ∧ IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q) ↔
          ∃ σ : Equiv.Perm (Fin n), q = P ∘ σ := by
  have hα : 1 < α := by linarith
  obtain ⟨P,hP,hE,hs,ht,ho⟩ := smallEnd_orbit (NeZero.pos n) hα hh
  obtain ⟨h2,hr⟩ := smallEnd_no_repeat hs
  obtain ⟨hN,hL⟩ := min_left_label hα hP hE h2 hr
  have hm := (gaussian_strong_min_iff ha hP hE).mpr hs
  refine ⟨P,hP,hE,ht,hN,hL,hm,?_⟩
  intro q
  constructor
  · rintro ⟨hq,he,hmin⟩
    exact ho q hq he (gaussian_strong_min_shape ha hq he hmin)
  rintro ⟨σ,rfl⟩
  exact ⟨law_permute hP σ,(entropy_permute α P σ).trans hE,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm P σ).trans_le (isMinOn_iff.mp hm r h)⟩

end Selection
