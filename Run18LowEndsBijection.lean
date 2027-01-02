import Run18LowEndsLabels

/-! The two singular labels determine the law and can be recovered
from it. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p q : Fin n → ℝ} {a h x y : ℝ}

theorem lowends18_injective (hy : 0 < y) (hx : y < x) :
    Function.Injective (lowends18Law (n := n) x y) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  have h1 := (lowends18_classes hy hx ⟨i,j⟩ i).1.mpr rfl
  have h2 := (lowends18_classes hy hx ⟨i,j⟩ j.val).2.mpr rfl
  rw [he] at h1 h2
  have hik : i = k := (lowends18_classes hy hx ⟨k,l⟩ i).1.mp h1
  subst k
  have hjl : j = l := Subtype.ext ((lowends18_classes hy hx ⟨i,l⟩ j.val).2.mp h2)
  rw [hjl]

theorem lowends18_labels (ht : TwoMass p 1 1 x y) :
    ∃ s : LowEnds18Labels n, lowends18Law x y s = p := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ht.2.2.1
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp ht.2.2.2.1
  have ha (r) : p r = x ↔ r = i := by rw [← mem_massClass,hi,Finset.mem_singleton]
  have hb (r) : p r = y ↔ r = j := by rw [← mem_massClass,hj,Finset.mem_singleton]
  have hne : j ≠ i := fun e => ht.2.1.ne (((hb j).mpr rfl).symm.trans ((ha j).mpr e))
  refine ⟨⟨i,j,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩⟩,?_⟩
  ext r
  change (if r = i then x else if r = j then y else 0) = p r
  split_ifs with h g
  · exact ((ha r).mpr h).symm
  · exact ((hb r).mpr g).symm
  exact (((ht.2.2.2.2 r).resolve_left (mt (ha r).mp h)).resolve_left (mt (hb r).mp g)).symm

end Selection
