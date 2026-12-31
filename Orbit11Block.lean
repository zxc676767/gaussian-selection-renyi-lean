import TwoLevelBlocks

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Finset

/-- Three ordered blocks of labels, with the middle block possibly empty.
Labels outside the three blocks have probability zero. -/
structure Orbit11Block (n k l m : ℕ) where
  first : Finset (Fin n)
  second : Finset (Fin n)
  third : Finset (Fin n)
  ab : Disjoint first second
  ac : Disjoint first third
  bc : Disjoint second third
  cardA : first.card = k
  cardB : second.card = l
  cardC : third.card = m

namespace Orbit11Block
variable {n k l m : ℕ} {x y z : ℝ} (B : Orbit11Block n k l m)

def support := B.first ∪ B.second ∪ B.third

def vector (x y z : ℝ) (i : Fin n) : ℝ :=
  if i ∈ B.first then x else if i ∈ B.second then y else if i ∈ B.third then z else 0

theorem vecA {i : Fin n} (hi : i ∈ B.first) : B.vector x y z i = x := by
  simp [vector,hi]

theorem vecB {i : Fin n} (hi : i ∈ B.second) : B.vector x y z i = y := by
  simp [vector,hi,Finset.disjoint_left.mp B.ab.symm hi]

theorem vecC {i : Fin n} (hi : i ∈ B.third) : B.vector x y z i = z := by
  simp [vector,hi,Finset.disjoint_left.mp B.ac.symm hi,Finset.disjoint_left.mp B.bc.symm hi]

theorem vecZero {i : Fin n} (hi : i ∉ B.support) : B.vector x y z i = 0 := by
  simp only [support,Finset.mem_union,not_or] at hi
  simp [vector,hi]

theorem split : Disjoint (B.first ∪ B.second) B.third :=
  Finset.disjoint_union_left.mpr ⟨B.ac,B.bc⟩

theorem size : B.support.card = k + l + m := by
  rw [support,card_union_of_disjoint B.split,card_union_of_disjoint B.ab,
    B.cardA,B.cardB,B.cardC]

include B in
theorem bound : k+l+m ≤ n := by
  rw [← B.size]
  simpa using B.support.card_le_univ

theorem supported (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    positiveSupport (B.vector x y z) = B.support := by
  ext i
  rw [mem_positiveSupport]
  by_cases h : i ∈ B.support
  · simp only [h,iff_true]
    simp only [support,Finset.mem_union] at h
    rcases h with (h|h)|h
    · rwa [B.vecA h]
    · rwa [B.vecB h]
    · rwa [B.vecC h]
  rw [B.vecZero h]
  simp [h]

theorem sum (x y z : ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (B.vector x y z i) = k * f x + l * f y + m * f z := by
  have h₁ : (∑ i ∈ B.first, f (B.vector x y z i)) = ∑ _ ∈ B.first, f x :=
    sum_congr rfl fun _ hi => congrArg f (B.vecA hi)
  have h₂ : (∑ i ∈ B.second, f (B.vector x y z i)) = ∑ _ ∈ B.second, f y :=
    sum_congr rfl fun _ hi => congrArg f (B.vecB hi)
  have h₃ : (∑ i ∈ B.third, f (B.vector x y z i)) = ∑ _ ∈ B.third, f z :=
    sum_congr rfl fun _ hi => congrArg f (B.vecC hi)
  rw [← sum_subset (subset_univ B.support) (fun i _ h => by rw [B.vecZero h,hf]),
    support,sum_union B.split,sum_union B.ab,h₁,h₂,h₃]
  simp only [sum_const,nsmul_eq_mul,B.cardA,B.cardB,B.cardC]

theorem prod (x y z : ℝ) (f : ℝ → ℝ) :
    ∏ i ∈ B.support, f (B.vector x y z i) = f x ^ k * f y ^ l * f z ^ m := by
  have h₁ : (∏ i ∈ B.first, f (B.vector x y z i)) = ∏ _ ∈ B.first, f x :=
    prod_congr rfl fun _ hi => congrArg f (B.vecA hi)
  have h₂ : (∏ i ∈ B.second, f (B.vector x y z i)) = ∏ _ ∈ B.second, f y :=
    prod_congr rfl fun _ hi => congrArg f (B.vecB hi)
  have h₃ : (∏ i ∈ B.third, f (B.vector x y z i)) = ∏ _ ∈ B.third, f z :=
    prod_congr rfl fun _ hi => congrArg f (B.vecC hi)
  rw [support,prod_union B.split,prod_union B.ab,h₁,h₂,h₃]
  simp only [prod_const,B.cardA,B.cardB,B.cardC]

theorem vector_law (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Law (B.vector x y z) ↔ k*x+l*y+m*z = 1 := by
  have he := B.sum x y z id rfl
  dsimp only [id] at he
  refine ⟨fun hp => he.symm.trans hp.2,fun h => ⟨?_,he.trans h⟩⟩
  intro i
  unfold vector
  split_ifs <;> first | exact le_rfl | exact hx.le | exact hy.le | exact hz.le

end Orbit11Block

end Selection
