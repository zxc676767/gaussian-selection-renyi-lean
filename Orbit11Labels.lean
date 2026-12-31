import Orbit11Canon
import TwoLevelFinite

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {p : Fin n → ℝ} {x y z : ℝ}

structure Orbit11Levels (p : Fin n → ℝ) (k l m : ℕ) (x y z : ℝ) : Prop where
  pos : 0 < z
  low : z < y
  top : y < x
  left : 0 < k
  right : 0 < m
  cardA : (massClass p x).card = k
  cardB : (massClass p y).card = l
  cardC : (massClass p z).card = m
  cover : ∀ i, p i = x ∨ p i = y ∨ p i = z ∨ p i = 0

theorem orbit11_card_pos {x : ℝ} (h : x ∈ positiveMasses p) :
    0 < (massClass p x).card := by
  obtain ⟨i,_,hi⟩ := mem_positiveMasses.mp h
  exact Finset.card_pos.mpr ⟨i,mem_massClass.mpr hi⟩

theorem orbit11_three (hp : Law p) (hc : (positiveMasses p).card = 3) :
    ∃ k l m x y z, 0 < l ∧ Orbit11Levels p k l m x y z := by
  let f := (positiveMasses p).orderIsoOfFin hc
  have hzy : (f 0).val < (f 1).val := f.strictMono (by decide : (0 : Fin 3) < 1)
  have hyx : (f 1).val < (f 2).val := f.strictMono (by decide : (1 : Fin 3) < 2)
  obtain ⟨i,hi,hz⟩ := mem_positiveMasses.mp (f 0).2
  refine ⟨_,_,_,(f 2).val,(f 1).val,(f 0).val,orbit11_card_pos (f 1).2,hi.trans_eq hz,
    hzy,hyx,orbit11_card_pos (f 2).2,orbit11_card_pos (f 0).2,rfl,rfl,rfl,?_⟩
  intro j
  rcases (hp.1 j).eq_or_lt with h|h
  · exact Or.inr (Or.inr (Or.inr h.symm))
  obtain ⟨r,hr⟩ := f.surjective ⟨p j,mem_positiveMasses.mpr ⟨j,h,rfl⟩⟩
  have he : p j = (f r).val := (congrArg Subtype.val hr).symm
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl|rfl|rfl
  · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inl he)
  exact Or.inl he

theorem orbit11_two (hk : 0 < k) (hm : 0 < m) (ht : TwoMass p k m x z) :
    Orbit11Levels p k 0 m x ((x+z)/2) z := by
  have hx := ht.2.1
  refine ⟨ht.1,by linarith,by linarith,hk,hm,ht.2.2.1,?_,ht.2.2.2.1,?_⟩
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro i hi
    have he := mem_massClass.mp hi
    rcases ht.2.2.2.2 i with e|e|e <;> linarith [ht.1]
  intro i
  exact (ht.2.2.2.2 i).imp_right Or.inr

theorem orbit11_distinct (p : Fin n → ℝ) (he : x ≠ y) :
    Disjoint (massClass p x) (massClass p y) :=
  Finset.disjoint_left.mpr fun _ hi hj => he ((mem_massClass.mp hi).symm.trans (mem_massClass.mp hj))

namespace Orbit11Levels
variable (L : Orbit11Levels p k l m x y z)

def block : Orbit11Block n k l m :=
  ⟨massClass p x,massClass p y,massClass p z,
    orbit11_distinct _ L.top.ne',orbit11_distinct _ (L.low.trans L.top).ne',
    orbit11_distinct _ L.low.ne',L.cardA,L.cardB,L.cardC⟩

theorem vector : p = L.block.vector x y z := by
  ext i
  rcases L.cover i with h|h|h|h
  · exact h.trans (L.block.vecA (mem_massClass.mpr h)).symm
  · exact h.trans (L.block.vecB (mem_massClass.mpr h)).symm
  · exact h.trans (L.block.vecC (mem_massClass.mpr h)).symm
  have hz := L.pos
  have hy := hz.trans L.low
  have hx := hy.trans L.top
  simp [block,Orbit11Block.vector,mem_massClass,h,hz.ne,hy.ne,hx.ne]

theorem support : positiveSupport p = L.block.support :=
  (congrArg positiveSupport L.vector).trans
    (L.block.supported ((L.pos.trans L.low).trans L.top) (L.pos.trans L.low) L.pos)

include L

theorem size : (positiveSupport p).card = k+l+m :=
  (congrArg Finset.card L.support).trans L.block.size

theorem bound : k+l+m ≤ n := L.block.bound

theorem exists_a : ∃ i, p i = x := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp ((show 0 < k from L.left).trans_eq L.cardA.symm)
  exact ⟨i,mem_massClass.mp hi⟩

theorem exists_b (hl : 0 < l) : ∃ i, p i = y := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (hl.trans_eq L.cardB.symm)
  exact ⟨i,mem_massClass.mp hi⟩

theorem exists_c : ∃ i, p i = z := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (L.right.trans_eq L.cardC.symm)
  exact ⟨i,mem_massClass.mp hi⟩

theorem noe_b (hl : l = 0) (i : Fin n) : p i ≠ y := by
  intro h
  have hh := Finset.card_pos.mpr (show (massClass p y).Nonempty from ⟨i,mem_massClass.mpr h⟩)
  rw [L.cardB,hl] at hh
  exact lt_irrefl _ hh

theorem lower (i : Fin n) (hi : 0 < p i) : z ≤ p i := by
  rcases L.cover i with e|e|e|e
  · exact (L.low.trans L.top).le.trans_eq e.symm
  · exact L.low.le.trans_eq e.symm
  · exact e.ge
  exact (hi.ne' e).elim

theorem upper (i : Fin n) : p i ≤ x := by
  rcases L.cover i with e|e|e|e
  · exact e.le
  · exact e.trans_le L.top.le
  · exact e.trans_le (L.low.trans L.top).le
  exact e.trans_le ((L.pos.trans L.low).trans L.top).le

end Orbit11Levels

end Selection
