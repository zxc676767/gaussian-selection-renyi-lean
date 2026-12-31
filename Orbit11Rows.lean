import Orbit11Labels

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {p : Fin n → ℝ} {x y z : ℝ}

/-- The Boolean argument is true on the maximum side. -/
def Orbit11Row (upper : Bool) (k l m : ℕ) : Prop :=
  if upper then l ≤ 1 else (k = 1 ∨ m = 1) ∧ (0 < l → k = 1 ∧ m = 1)

def Orbit11Rule (upper : Bool) (p : Fin n → ℝ) : Prop :=
  if upper then
    ∀ i j k, 0 < p i → p i < p j → p j < p k → ∃! r, p r = p j
  else
    (∀ i j, 0 < p i → p i < p j → (∃! r, p r = p i) ∨ (∃! r, p r = p j)) ∧
    (∀ i j k, 0 < p i → p i < p j → p j < p k → (∃! r, p r = p i) ∧ (∃! r, p r = p k))

theorem orbit11_class_one (ho : ∃! i, p i = x) : (massClass p x).card = 1 := by
  obtain ⟨i,hi,h⟩ := ho
  apply Finset.card_eq_one.mpr
  refine ⟨i,?_⟩
  ext j
  rw [mem_massClass,Finset.mem_singleton]
  exact ⟨h j,fun e => e.symm ▸ hi⟩

theorem Orbit11Levels.row (L : Orbit11Levels p k l m x y z) {upper : Bool}
    (hr : Orbit11Rule upper p) : Orbit11Row upper k l m := by
  obtain ⟨i,hi⟩ := L.exists_a
  obtain ⟨j,hj⟩ := L.exists_c
  have hj' : 0 < p j := L.pos.trans_eq hj.symm
  cases upper
  · simp only [Orbit11Rule,Orbit11Row,Bool.false_eq_true,if_false] at hr ⊢
    constructor
    · have hji := hr.1 j i hj' ((hj.trans_lt (L.low.trans L.top)).trans_eq hi.symm)
      rw [hi,hj] at hji
      exact hji.symm.imp (fun h => L.cardA.symm.trans (orbit11_class_one h))
        (fun h => L.cardC.symm.trans (orbit11_class_one h))
    intro hl
    obtain ⟨r,he⟩ := L.exists_b hl
    have hjr := (hj.trans_lt L.low).trans_eq he.symm
    have hri := (he.trans_lt L.top).trans_eq hi.symm
    have ht := hr.2 j r i hj' hjr hri
    rw [hi,hj] at ht
    exact ⟨L.cardA.symm.trans (orbit11_class_one ht.2),L.cardC.symm.trans (orbit11_class_one ht.1)⟩
  simp only [Orbit11Rule,Orbit11Row,if_true] at hr ⊢
  rcases Nat.eq_zero_or_pos l with he|hl
  · omega
  obtain ⟨r,he⟩ := L.exists_b hl
  have hmid := hr j r i hj' ((hj.trans_lt L.low).trans_eq he.symm)
    ((he.trans_lt L.top).trans_eq hi.symm)
  rw [he] at hmid
  exact (L.cardB.symm.trans (orbit11_class_one hmid)).le

theorem orbit11_split (hp : Law p) (hc : (positiveMasses p).card ≤ 3) :
    (∃ j : ℕ, 0 < j ∧ TwoPattern p j 0) ∨
      ∃ k l m x y z, Orbit11Levels p k l m x y z := by
  rcases le_or_gt (positiveMasses p).card 2 with h2|h3
  · obtain ⟨k,m,hk,_,x,z,ht⟩ := massPattern_small hp h2
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · exact Or.inl ⟨_,hk,x,z,ht⟩
    exact Or.inr ⟨_,_,_,_,_,_,orbit11_two hk hm ht⟩
  obtain ⟨k,l,m,x,y,z,_,L⟩ := orbit11_three hp (le_antisymm hc h3)
  exact Or.inr ⟨k,l,m,x,y,z,L⟩

end Selection
