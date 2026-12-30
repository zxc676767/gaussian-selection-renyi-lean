import NearExtremaShape
import NearOrbit
import RepeatLabel
import ImprovedList

/-! Pruning the two-level list. At most one entropy endpoint and
one single-large-mass branch per support size need to be retained. -/
noncomputable section
open Finset Real Set
namespace Selection
variable {n : ℕ} {p q : Fin n → ℝ} {α h : ℝ}

def Reg8Candidate (h : ℝ) (p : Fin n → ℝ) : Prop :=
  (TwoPattern p ⌈exp h⌉₊ 0 ∨ TwoPattern p (⌈exp h⌉₊-1) 1) ∨
    ∃ l : ℕ, 1 < l ∧ 1+l ≤ n ∧ TwoPattern p 1 l

def reg8List (n : ℕ) (α h : ℝ) : Set (Fin n → ℝ) :=
  {p | p ∈ twoList n α h ∧ Reg8Candidate h p}

theorem reg8List_finite (n : ℕ) (ha : 1 < α) (h : ℝ) :
    (reg8List n α h).Finite :=
  (twoList_finite n ha h).subset (fun _ hp => hp.1)

theorem Reg8Candidate.perm (hp : Reg8Candidate h p) (σ : Equiv.Perm (Fin n)) :
    Reg8Candidate h (p ∘ σ) := by
  rcases hp with (ht|ht)|⟨l,h1,h2,ht⟩
  · exact Or.inl (Or.inl (ht.perm σ))
  · exact Or.inl (Or.inr (ht.perm σ))
  exact Or.inr ⟨l,h1,h2,ht.perm σ⟩

theorem reg8_pattern (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (h2 : (positiveMasses p).card ≤ 2) (hs : NearMinimumShape p) :
    Reg8Candidate h p := by
  obtain ⟨k,l,hk,hn,x,y,ht⟩ := massPattern_small hp h2
  rcases le_or_gt l 1 with hl|hl
  · have hsmall : smallEnd p := ⟨k,l,hk,hl,x,y,ht⟩
    exact Or.inl (min_left_label ha hp he h2 (smallEnd_no_repeat hsmall).2).2
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (massClass p y).card by
    rw [ht.2.2.2.1]; exact zero_lt_one.trans hl)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (massClass p x).card by
    rw [ht.2.2.1]; exact hk)
  have hrep : MassRepeated p y := by
    by_contra hn'
    have h := near_orbit_simple hn'
    rw [ht.2.2.2.1] at h
    exact not_lt.mpr h hl
  have hnrep : ¬MassRepeated p x := by
    have hi' := mem_massClass.mp hi
    have hj' := mem_massClass.mp hj
    have h := hs.2.1 i j (ht.1.trans_eq hi'.symm) ((hi'.trans_lt ht.2.1).trans_eq hj'.symm)
    rw [hi',hj'] at h
    exact fun hbad => h ⟨hrep,hbad⟩
  have hu := near_orbit_simple hnrep
  rw [ht.2.2.1] at hu
  have h1 : k = 1 := by omega
  subst k
  exact Or.inr ⟨l,hl,hn,x,y,ht⟩

theorem reg8_list_orbit (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (h2 : (positiveMasses p).card ≤ 2) (hs : NearMinimumShape p) :
    ∃ q ∈ reg8List n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨q,hq,σ,eq⟩ := twoList_orbit ha hp he h2
  have hw := (reg8_pattern ha hp he h2 hs).perm σ.symm
  rw [eq,show (q ∘ σ) ∘ σ.symm = q by ext i; simp] at hw
  exact ⟨q,⟨hq,hw⟩,σ,eq⟩

end Selection
