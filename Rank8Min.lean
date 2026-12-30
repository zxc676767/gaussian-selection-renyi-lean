import Rank8Global

/-! All global minima at high entropy for any order above one. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem gaussian_rank_min_shape (ha : 1 < α) (hn : ((1 + rankN (rankR (α-1)) : ℕ) : ℝ) < exp h) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) : smallEnd p := by
  by_contra hf
  have hl := entropy_support_lower_bound hp ha
  rw [he] at hl
  exact hn.not_le (Nat.ceil_le.mp (hl.trans (rank_min_law ha hp he hm hf).1))

theorem gaussian_rank_min_iff (ha : 1 < α) (hn : ((1 + rankN (rankR (α-1)) : ℕ) : ℝ) < exp h) (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔ smallEnd p := by
  refine ⟨gaussian_rank_min_shape ha hn hp he,fun hs => ?_⟩
  have hα := ha
  have hh := (entropy_attainable_iff (NeZero.pos n) hα h).mp ⟨p,hp,he⟩
  obtain ⟨q,_,hq,eq,_,_,hb⟩ := gaussianWidth_extrema hα hh
  have hm : IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMinOn_iff.mpr fun r hr => (hb r hr.1 hr.2).1
  obtain ⟨h2,hr⟩ := smallEnd_no_repeat hs
  obtain ⟨h3,ht⟩ := smallEnd_no_repeat (gaussian_rank_min_shape ha hn hq eq hm)
  obtain ⟨σ,hσ⟩ := min_left_orbit hα hp he h2 hr hq eq h3 ht
  have hw := (congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)
  exact isMinOn_iff.mpr fun r h => hw.trans_le (isMinOn_iff.mp hm r h)

theorem gaussian_rank_P (ha : 1 < α) (hn : ((1 + rankN (rankR (α-1)) : ℕ) : ℝ) < exp h) (hh : h ∈ Icc 0 (log n)) :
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
  have hm := (gaussian_rank_min_iff ha hn hP hE).mpr hs
  refine ⟨P,hP,hE,ht,hN,hL,hm,?_⟩
  intro q
  constructor
  · rintro ⟨hq,he,hmin⟩
    exact ho q hq he (gaussian_rank_min_shape ha hn hq he hmin)
  rintro ⟨σ,rfl⟩
  exact ⟨law_permute hP σ,(entropy_permute α P σ).trans hE,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm P σ).trans_le (isMinOn_iff.mp hm r h)⟩

end Selection
