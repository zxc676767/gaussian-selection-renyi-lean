import Rank8Stable
import Rank8Min
import StrongShortScale
import TwoLevelFinite

noncomputable section
open Real Set Finset
namespace Selection
variable {n m : ℕ} {p : Fin n → ℝ} {q : Fin m → ℝ} {α h x : ℝ}

theorem SameMasses.positive_subset (hs : SameMasses p q) :
    positiveMasses p ⊆ positiveMasses q := by
  obtain ⟨e,he⟩ := hs
  intro a ha
  obtain ⟨i,hi,heq⟩ := mem_positiveMasses.mp ha
  let t : ↥(positiveSupport p) := ⟨i,mem_positiveSupport.mpr hi⟩
  exact mem_positiveMasses.mpr ⟨e t,mem_positiveSupport.mp (e t).property,(he t).symm.trans heq⟩

theorem SameMasses.min_down [NeZero n] [NeZero m] (hs : SameMasses p q) (ha : 1 < α)
    (hp : Law p) (hq : Law q) (hm : m ≤ n)
    (hmin : IsMinOn gaussianWidth {x | Law x ∧ entropy α x = h} p) :
    IsMinOn gaussianWidth {x | Law x ∧ entropy α x = h} q := by
  apply isMinOn_iff.mpr
  rintro y ⟨hy,hey⟩
  have hc : (positiveSupport y).card ≤ n := by
    exact (show (positiveSupport y).card ≤ m by simpa using card_le_univ (positiveSupport y)).trans hm
  obtain ⟨r,hr,hsr⟩ := rank_copy hy hc
  rw [← hs.width_eq hp hq,hsr.width_eq hy hr]
  exact isMinOn_iff.mp hmin r ⟨hr,(hsr.entropy_eq hy hr ha).symm.trans hey⟩

theorem box8_down [NeZero n] [NeZero (positiveSupport p).card] (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hmin : IsMinOn gaussianWidth {x | Law x ∧ entropy α x = h} p)
    (hu : 2 < (positiveMasses p).card) :
    ∃ q : Fin (positiveSupport p).card → ℝ, Law q ∧ entropy α q = h ∧
      (∀ j, 0 < q j) ∧ IsMinOn gaussianWidth {x | Law x ∧ entropy α x = h} q ∧
      2 < (positiveMasses q).card ∧ SameMasses p q := by
  obtain ⟨q,hq,hs⟩ := rank_copy hp (le_refl (positiveSupport p).card)
  refine ⟨q,hq,(hs.entropy_eq hp hq ha).symm.trans he,?_,
    hs.min_down ha hp hq (by simpa using card_le_univ (positiveSupport p)) hmin,
    hu.trans_le (card_le_card hs.positive_subset),hs⟩
  obtain ⟨e,_⟩ := hs
  have hc : (positiveSupport q).card = (positiveSupport p).card := by
    simpa using Fintype.card_congr e.symm
  have hu' : positiveSupport q = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hc)
  intro j
  exact mem_positiveSupport.mp (by rw [hu']; exact Finset.mem_univ j)

theorem box8_ranks {β : ℝ} (hβ : 1/10^9 < β) :
    rankN (rankR β) ≤ rankN 95000 := by
  have hr : rankR β ≤ 95000 := by
    have hb : 0 < β := by linarith only [hβ]
    rw [rankR,div_le_iff₀ (sqrt_pos.mpr hb)]
    have hs := sq_sqrt hb.le
    by_contra! h
    have hc := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
    linarith only [hs,hβ,hc]
  rcases rankN_exact (rankR β) with h|⟨hj,hh⟩
  · rw [h];exact Nat.zero_le _
  exact rankN_test hj (hh.trans hr)

theorem box8_exception (hu : 2 < (positiveMasses p).card) : ¬smallEnd p := by
  rintro ⟨_,_,_,_,_,_,ht⟩
  exact (not_lt_of_ge ht.small) hu

end Selection
