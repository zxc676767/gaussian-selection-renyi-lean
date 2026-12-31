import Bound11Swap
import Rank8Orbits

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap Finset
variable {n : ℕ} {p q v : Fin n → ℝ} {α h : ℝ} {k : Fin n}

def bound11Peak (p : Fin n → ℝ) :=
  (positiveMasses p).card ≤ 2 ∧ ∀ i j, 0 < p i → p i < p j → ¬MassRepeated p (p j)

theorem bound11_peak_pair (hk : ∀ i, 0 < p i → p k ≤ p i)
    (hp : 0 < p k) (hn : ¬ bound11Peak p) :
    ∃ i j, p k < p j ∧ p j ≤ p i ∧ i ≠ j := by
  have ht : (rankAbove p k).Nonempty := by
    by_contra hf
    have eq (i : Fin n) (hi : 0 < p i) : p i = p k := le_antisymm (le_of_not_gt fun hg =>
      hf ⟨i,mem_filter.mpr ⟨mem_positiveSupport.mpr hi,hg⟩⟩) (hk i hi)
    exact hn ⟨rank_two_labels (y := p k) (fun i hi => Or.inl (eq i hi)),
      fun i j hi hij => (hij.ne ((eq i hi).trans (eq j (hi.trans hij)).symm)).elim⟩
  obtain ⟨j,hj,hl⟩ := exists_min_image (rankAbove p k) p ht
  by_contra hf
  have eq (i : Fin n) (hi : p k < p i) : i = j := by
    by_contra hne
    exact hf ⟨i,j,(mem_filter.mp hj).2,
      hl i (mem_filter.mpr ⟨mem_positiveSupport.mpr (hp.trans hi),hi⟩),hne⟩
  apply hn
  constructor
  · apply rank_two_labels (x := p k) (y := p j)
    intro i hi
    rcases (hk i hi).eq_or_lt with h|h
    · exact Or.inl h.symm
    exact Or.inr (congrArg p (eq i h))
  intro i l hi hil hr
  obtain ⟨a,b,hne,ha,hb⟩ := hr
  have ht := (hk i hi).trans_lt hil
  exact hne ((eq a (ht.trans_eq ha.symm)).trans (eq b (ht.trans_eq hb.symm)).symm)

theorem bound11_peak_pattern (ha : 1 < α) (hp : Law p) (hn : (positiveSupport p).card = 3)
    (he : entropy α p < log 3) (hx : bound11Peak p) : TwoPattern p 1 2 := by
  obtain ⟨k,l,hk,_,x,y,ht⟩ := massPattern_small hp hx.1
  have hc := ht.support_card.symm.trans hn
  rcases Nat.eq_zero_or_pos l with rfl|hl
  · have he' := ht.emptyEntropy hp ha
    rw [show k = 3 by omega] at he'
    exact (he.ne (by simpa using he')).elim
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (massClass p y).card by rw [ht.2.2.2.1]; exact hl)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (massClass p x).card by rw [ht.2.2.1]; exact hk)
  have h := near_orbit_simple (hx.2 i j (ht.1.trans_eq (mem_massClass.mp hi).symm)
    ((mem_massClass.mp hi).trans_lt (ht.2.1.trans_eq (mem_massClass.mp hj).symm)))
  rw [mem_massClass.mp hj,ht.2.2.1] at h
  rw [show k = 1 by omega,show l = 2 by omega] at ht
  exact ⟨x,y,ht⟩

theorem bound11_Q3_orbit (ha : 1 < α) (hp : Law p) (hq : Law q) (he : entropy α p = entropy α q)
    (hP : TwoPattern p 1 2) (hQ : TwoPattern q 1 2) :
    ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨x,y,hxy⟩ := hP
  obtain ⟨u,v,huv⟩ := hQ
  obtain ⟨a,ha',hx,hy⟩ := hxy.root (by decide) (by decide) ha hp he
  obtain ⟨hu',hv⟩ := ha'.identify (by decide) (by decide) ha huv hq rfl
  rw [hx,hy] at hxy
  rw [hu',hv] at huv
  exact huv.permutation hxy

end Selection
