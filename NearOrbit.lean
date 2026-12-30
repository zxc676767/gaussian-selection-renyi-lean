import TwoLevelRestricted
import SecantLevels

/-! On the full-support two-level locus, specifying which of the two
levels is simple determines a single permutation orbit at fixed entropy.
The entropy endpoint, including dimension one, is handled separately. -/
noncomputable section
open Finset
namespace Selection

variable {n : ℕ} {p q : Fin n → ℝ} {α : ℝ}

theorem near_orbit_simple {x : ℝ} (h : ¬MassRepeated p x) :
    (massClass p x).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  exact Classical.byContradiction fun hne => h ⟨i,j,hne,mem_massClass.mp hi,mem_massClass.mp hj⟩

theorem near_orbit_pattern (high : Bool) (ha : 1 < α)
    (hp : Law p) (hp' : ∀ i, 0 < p i) (hp2 : (positiveMasses p).card ≤ 2)
    (hu : entropy α p ≠ Real.log n)
    (hm : ∀ i j, p i < p j → ¬MassRepeated p (if high then p j else p i)) :
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ k+l = n ∧ (if high then k else l) = 1 ∧ TwoPattern p k l := by
  obtain ⟨k,l,hk,_,x,y,ht⟩ := massPattern_small hp hp2
  have hn := ht.support_card.symm.trans (support_all_iff.mp hp')
  rcases Nat.eq_zero_or_pos l with rfl|hl
  · rw [Nat.add_zero] at hn
    exact (hu ((ht.emptyEntropy hp ha).trans (congrArg (fun i : ℕ => Real.log i) hn))).elim
  refine ⟨k,l,hk,hl,hn,?_,x,y,ht⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (massClass p y).card by rw [ht.2.2.2.1]; exact hl)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (massClass p x).card by rw [ht.2.2.1]; exact hk)
  have h := near_orbit_simple (hm i j ((mem_massClass.mp hi).trans_lt
    (ht.2.1.trans_eq (mem_massClass.mp hj).symm)))
  rw [mem_massClass.mp hi,mem_massClass.mp hj] at h
  cases high <;> simp [ht.2.2.1,ht.2.2.2.1] at h ⊢ <;> omega

theorem near_orbit_side (high : Bool) (ha : 1 < α)
    (hp : Law p) (hq : Law q) (he : entropy α p = entropy α q)
    (hp' : ∀ i, 0 < p i) (hq' : ∀ i, 0 < q i)
    (hp2 : (positiveMasses p).card ≤ 2) (hq2 : (positiveMasses q).card ≤ 2)
    (hpm : ∀ i j, p i < p j → ¬MassRepeated p (if high then p j else p i))
    (hqm : ∀ i j, q i < q j → ¬MassRepeated q (if high then q j else q i)) :
    ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  by_cases hu : entropy α p = Real.log n
  · refine ⟨Equiv.refl _,funext fun i => ?_⟩
    exact ((entropy_eq_log_iff hp ha).mp hu i).trans
      ((entropy_eq_log_iff hq ha).mp (he.symm.trans hu) i).symm
  obtain ⟨k,l,hk,hl,hn,h1,x,y,hxy⟩ := near_orbit_pattern high ha hp hp' hp2 hu hpm
  obtain ⟨k',l',_,_,hn',h1',u,v,huv⟩ :=
    near_orbit_pattern high ha hq hq' hq2 (fun h => hu (he.trans h)) hqm
  have heq : k = k' ∧ l = l' := by
    cases high <;> simp at h1 h1' <;> omega
  obtain ⟨rfl,rfl⟩ := heq
  obtain ⟨a,ha',hx,hy⟩ := hxy.root hk hl ha hp he
  obtain ⟨hu',hv⟩ := ha'.identify hk hl ha huv hq rfl
  rw [hx,hy] at hxy
  rw [hu',hv] at huv
  exact huv.permutation hxy

theorem near_orbit_hi [NeZero n] (ha : 1 < α) (hp : Law p) (hq : Law q)
    (he : entropy α p = entropy α q) (hp' : ∀ i, 0 < p i) (hq' : ∀ i, 0 < q i)
    (hp2 : (positiveMasses p).card ≤ 2) (hq2 : (positiveMasses q).card ≤ 2)
    (hpm : ∀ i j, p i < p j → ¬MassRepeated p (p j))
    (hqm : ∀ i j, q i < q j → ¬MassRepeated q (q j)) :
    ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ :=
  near_orbit_side true ha hp hq he hp' hq' hp2 hq2 hpm hqm

theorem near_orbit_lo [NeZero n] (ha : 1 < α) (hp : Law p) (hq : Law q)
    (he : entropy α p = entropy α q) (hp' : ∀ i, 0 < p i) (hq' : ∀ i, 0 < q i)
    (hp2 : (positiveMasses p).card ≤ 2) (hq2 : (positiveMasses q).card ≤ 2)
    (hpm : ∀ i j, p i < p j → ¬MassRepeated p (p i))
    (hqm : ∀ i j, q i < q j → ¬MassRepeated q (q i)) :
    ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ :=
  near_orbit_side false ha hp hq he hp' hq' hp2 hq2 hpm hqm

end Selection
