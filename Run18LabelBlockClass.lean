import Orbit11Canon

/-! For any strictly ordered positive masses the three level sets recover their blocks, even for empty blocks. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Finset
variable {x y z : ℝ} {upper : Bool}

theorem labelblock18_class (B : Orbit11Block n k l m) (hz : 0 < z)
    (hy : z < y) (hx : y < x) :
    massClass (B.vector x y z) x = B.first ∧
    massClass (B.vector x y z) y = B.second ∧
    massClass (B.vector x y z) z = B.third := by
  refine ⟨Eq.symm ?_,Eq.symm ?_,Eq.symm ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · exact fun _ hi => mem_massClass.mpr (B.vecA hi)
    simp [B.class_count hz hy hx,B.cardA]
  · apply Finset.eq_of_subset_of_card_le
    · exact fun _ hi => mem_massClass.mpr (B.vecB hi)
    simp [B.class_count hz hy hx,B.cardB,hx.ne]
  apply Finset.eq_of_subset_of_card_le
  · exact fun _ hi => mem_massClass.mpr (B.vecC hi)
  simp [B.class_count hz hy hx,B.cardC,hy.ne,(hy.trans hx).ne]

def labelblock18Move (B : Orbit11Block n k l m) (σ : Equiv.Perm (Fin n)) :
    Orbit11Block n k l m where
  first := B.first.map σ.symm.toEmbedding
  second := B.second.map σ.symm.toEmbedding
  third := B.third.map σ.symm.toEmbedding
  ab := (Finset.disjoint_map _).mpr B.ab
  ac := (Finset.disjoint_map _).mpr B.ac
  bc := (Finset.disjoint_map _).mpr B.bc
  cardA := by rw [card_map,B.cardA]
  cardB := by rw [card_map,B.cardB]
  cardC := by rw [card_map,B.cardC]

theorem labelblock18_move (B : Orbit11Block n k l m) (σ : Equiv.Perm (Fin n)) (x y z : ℝ) :
    (labelblock18Move B σ).vector x y z = B.vector x y z ∘ σ := by
  ext i
  simp only [Orbit11Block.vector,labelblock18Move,Function.comp_apply,mem_map_equiv,
    Equiv.symm_symm]

end Selection
