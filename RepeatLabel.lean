import TwoLevelRestrictedGaussian

/-! If two coincident smaller masses are impossible, the entropy
determines the entire two-level probability law up to permutation. -/
noncomputable section
open Finset
namespace Selection
variable {n : ℕ} {p q : Fin n → ℝ} {α h : ℝ}

theorem smallEnd_of_no_repeat (hp : Law p) (h2 : (positiveMasses p).card ≤ 2)
    (hr : ∀ i j k, 0 < p i → i ≠ j → p i = p j → p i < p k → False) :
    smallEnd p := by
  obtain ⟨k,l,hk,_,x,y,ht⟩ := massPattern_small hp h2
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (massClass p x).card by rw [ht.2.2.1]; exact hk)
  refine ⟨k,l,hk,?_,x,y,ht⟩
  rw [← ht.2.2.2.1]
  apply card_le_one.mpr
  intro i hi j hj
  have hi' := mem_massClass.mp hi
  by_contra hne
  exact hr i j u (ht.1.trans_eq hi'.symm) hne (hi'.trans (mem_massClass.mp hj).symm)
    ((hi'.trans_lt ht.2.1).trans_eq (mem_massClass.mp hu).symm)

theorem smallEnd_no_repeat (hs : smallEnd p) :
    (positiveMasses p).card ≤ 2 ∧
      ∀ i j k, 0 < p i → i ≠ j → p i = p j → p i < p k → False := by
  obtain ⟨a,b,_,hb,x,y,ht⟩ := hs
  refine ⟨ht.small,?_⟩
  intro i j k hi hne he hl
  have hk : p k ≤ x := by
    rcases ht.2.2.2.2 k with h|h|h
    · exact h.le
    · exact h.trans_le ht.2.1.le
    exact h.trans_le ht.px.le
  have hy : p i = y := ((ht.2.2.2.2 i).resolve_left (hl.trans_le hk).ne).resolve_right hi.ne'
  rw [← ht.2.2.2.1] at hb
  exact hne (card_le_one.mp hb i (mem_massClass.mpr hy) j (mem_massClass.mpr (he.symm.trans hy)))

theorem min_left_label (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (h2 : (positiveMasses p).card ≤ 2)
    (hr : ∀ i j k, 0 < p i → i ≠ j → p i = p j → p i < p k → False) :
    (positiveSupport p).card = ⌈Real.exp h⌉₊ ∧
      (TwoPattern p ⌈Real.exp h⌉₊ 0 ∨ TwoPattern p (⌈Real.exp h⌉₊-1) 1) := by
  have hs := smallEnd_of_no_repeat hp h2 hr
  refine ⟨smallEnd_support ha hp he hs,?_⟩
  obtain ⟨k,l,hk,hl,ht⟩ := hs
  have heq : ⌈Real.exp h⌉₊ = k+l := (endIndex_forced ha hp he hk hl ht).1
  rw [heq]
  rcases Nat.eq_zero_or_pos l with rfl|hpos
  · exact Or.inl ht
  right
  have hl' : l = 1 := by omega
  subst l
  exact ht

theorem min_left_orbit [NeZero n] (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (h2 : (positiveMasses p).card ≤ 2)
    (hr : ∀ i j k, 0 < p i → i ≠ j → p i = p j → p i < p k → False)
    (hq : Law q) (hf : entropy α q = h) (h3 : (positiveMasses q).card ≤ 2)
    (hs : ∀ i j k, 0 < q i → i ≠ j → q i = q j → q i < q k → False) :
    ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  have hh := (entropy_attainable_iff (NeZero.pos n) ha h).mp ⟨p,hp,he⟩
  obtain ⟨P,_,_,_,_,ho⟩ := smallEnd_orbit (NeZero.pos n) ha hh
  obtain ⟨σ,hσ⟩ := ho p hp he (smallEnd_of_no_repeat hp h2 hr)
  obtain ⟨τ,hτ⟩ := ho q hq hf (smallEnd_of_no_repeat hq h3 hs)
  refine ⟨σ.trans τ.symm,?_⟩
  rw [hσ,hτ]
  ext i
  simp

end Selection
