import Rank8High

noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h a T η : ℝ} {i j k : Fin n}

variable [NeZero n]

def rankQRange (n : ℕ) (α : ℝ) :=
  24/17 ≤ α ∨ (123/100 ≤ α ∧ 737854 ≤ n) ∨ rankN (rankU (α-1)) < n

theorem gaussian_rank_max_shape (ha : 1 < α) (hh : 0 < h) (hr : rankQRange n α)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (∀ i, 0 < p i) ∧ rankUpper p := by
  refine ⟨gaussian_max_full_support hp ha hh he hm,?_⟩
  rcases hr with ht|⟨ht,hn⟩|hn
  · exact rank_upper_strong ht hp hh he hm
  · exact rank_upper_many ht hn hp hh he hm
  by_contra hf
  exact hn.not_le (rank_max_law ha hh hp he hm hf).2.1

theorem gaussian_rank_max_iff (ha : 1 < α) (hh : 0 < h) (hr : rankQRange n α)
    (hp : Law p) (he : entropy α p = h) :
    IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔ (∀ i, 0 < p i) ∧ rankUpper p := by
  refine ⟨gaussian_rank_max_shape ha hh hr hp he,fun hs => ?_⟩
  have hl := (entropy_attainable_iff (NeZero.pos n) ha h).mp ⟨p,hp,he⟩
  obtain ⟨_,q,_,_,hq,eq,hb⟩ := gaussianWidth_extrema ha hl
  have hm : IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMaxOn_iff.mpr fun r h => (hb r h.1 h.2).2
  obtain ⟨hf,h2,hu⟩ := gaussian_rank_max_shape ha hh hr hq eq hm
  obtain ⟨σ,hσ⟩ := near_orbit_hi ha hp hq (he.trans eq.symm) hs.1 hf hs.2.1 h2 hs.2.2 hu
  have hw := (congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)
  exact isMaxOn_iff.mpr fun r h => (isMaxOn_iff.mp hm r h).trans_eq hw.symm

theorem gaussian_rank_Q (ha : 1 < α) (hh : 0 < h) (hu : h < log n) (hr : rankQRange n α) :
    ∃ Q ∈ fullList n α h, TwoPattern Q 1 (n-1) ∧
      ∀ p : Fin n → ℝ,
        (Law p ∧ entropy α p = h ∧ IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p) ↔
          ∃ σ : Equiv.Perm (Fin n), p = Q ∘ σ := by
  obtain ⟨Q,hQ,hT,ho⟩ := gaussian_Q_orbit ha hh hu
  have hmain (p : Fin n → ℝ) (hp : Law p) (he : entropy α p = h)
      (hm : IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p) :
      ∃ σ : Equiv.Perm (Fin n), p = Q ∘ σ := by
    obtain ⟨hf,h2,ht⟩ := gaussian_rank_max_shape ha hh hr hp he hm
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
