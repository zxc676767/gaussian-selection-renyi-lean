import Orbit11Block
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite

/-! Counting assignments of ordered mass classes to labels without
enumerating the permutation group. -/
noncomputable section
namespace Selection

variable {n k l m : ℕ}

abbrev Run18Labels (n k l : ℕ) :=
  Σ s : {s : Finset (Fin n) // s.card = k}, ↥((s.valᶜ : Finset (Fin n)).powersetCard l)

theorem run18_labels_card (n k l : ℕ) :
    Fintype.card (Run18Labels n k l) = n.choose k * (n-k).choose l := by
  have hc (x : {s : Finset (Fin n) // s.card = k}) : x.val.card = k := x.property
  unfold Run18Labels
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe,Finset.card_powersetCard,Finset.card_compl,
    Fintype.card_fin,hc,Finset.sum_const,Finset.card_univ,
    Fintype.card_finset_len,smul_eq_mul]

def Orbit11Block.labels18 (B : Orbit11Block n k l m) : Run18Labels n k l :=
  ⟨⟨B.first,B.cardA⟩,B.second,Finset.mem_powersetCard.mpr
    ⟨fun _ hi => Finset.mem_compl.mpr (fun h => Finset.disjoint_left.mp B.ab h hi),B.cardB⟩⟩

def run18_block (hn : k+l+m = n) (q : Run18Labels n k l) :
    Orbit11Block n k l m := by
  let s := q.1.val
  let t := q.2.val
  have ha : s.card = k := q.1.property
  have ht : t ∈ (sᶜ : Finset (Fin n)).powersetCard l := q.2.property
  have hsub := (Finset.mem_powersetCard.mp ht).1
  have hb := (Finset.mem_powersetCard.mp ht).2
  have hab : Disjoint s t := Finset.disjoint_left.mpr
    (fun _ hi hj => Finset.mem_compl.mp (hsub hj) hi)
  refine ⟨s,t,(s ∪ t)ᶜ,hab,?_,?_,ha,hb,?_⟩
  · exact Finset.disjoint_left.mpr
      (fun _ hi hj => Finset.mem_compl.mp hj (Finset.mem_union_left _ hi))
  · exact Finset.disjoint_left.mpr
      (fun _ hi hj => Finset.mem_compl.mp hj (Finset.mem_union_right _ hi))
  · rw [Finset.card_compl,Fintype.card_fin,Finset.card_union_of_disjoint hab,ha,hb]
    omega

theorem run18_blocks_ext {A B : Orbit11Block n k l m}
    (ha : A.first = B.first) (hb : A.second = B.second)
    (hc : A.third = B.third) : A = B := by
  cases A; cases B
  simp only at ha hb hc
  subst_vars
  rfl

theorem run18_blocks_card (hn : k+l+m = n) :
    Nat.card (Orbit11Block n k l m) = n.choose k * (n-k).choose l := by
  let E : Orbit11Block n k l m ≃ Run18Labels n k l :=
    { toFun := Orbit11Block.labels18
      invFun := run18_block hn
      left_inv := by
        intro B
        refine (run18_blocks_ext (A := B) (B := run18_block hn B.labels18) rfl rfl ?_).symm
        change B.third = (B.first ∪ B.second)ᶜ
        apply Finset.eq_of_subset_of_card_le
        · exact fun i hi => Finset.mem_compl.mpr
            (fun hij => Finset.disjoint_left.mp B.split hij hi)
        rw [Finset.card_compl,Fintype.card_fin,Finset.card_union_of_disjoint B.ab,
          B.cardA,B.cardB,B.cardC]
        omega
      right_inv := by intro q; rfl }
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,run18_labels_card]

end Selection

