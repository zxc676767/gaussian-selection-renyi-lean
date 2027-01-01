import PathDefect
import RepeatSplit
import Anchor11Entropy

noncomputable section
open Real Set
namespace Selection

/-- Nonnegativity of the diagonal comparison on the two linearized
constraints. It contains no hypothesis on optimality. -/
def D16 (α : ℝ) {n : ℕ} (p c : Fin n → ℝ) : Prop :=
  ∃ T η : ℝ, 0 < T ∧ (∀ i ∈ positiveSupport p, c i = η + T * (p i)^(α-1)) ∧
    ∀ d : Fin n → ℝ, (∑ i ∈ positiveSupport p, d i = 0) →
      (∑ i ∈ positiveSupport p, c i*d i = 0) → diagonalTest α T p c d

variable {n : ℕ} {p c d : Fin n → ℝ} {α h T η : ℝ} {i j : Fin n}

theorem PriceSolution.d16_tangent (hs : PriceSolution α h p c) (ha : 1 < α)
    (hi : 0 < p i) (hj : 0 < p j) (hne : p i ≠ p j)
    (hm : D16 α p c)
    (hc : ∀ k ∈ positiveSupport p, c k = η + T * (p k)^(α-1))
    (hd : ∑ k, d k = 0) (he : ∑ k, (p k)^(α-1)*d k = 0)
    (hz : ∀ k, p k = 0 → d k = 0) :
    diagonalTest α T p c d := by
  obtain ⟨R,z,_,hr,ht⟩ := hm
  have hpow : (p i)^(α-1) ≠ (p j)^(α-1) := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact (rpow_lt_rpow hi.le h (sub_pos.mpr ha)).ne
    exact (rpow_lt_rpow hj.le h (sub_pos.mpr ha)).ne'
  have hi' := mem_positiveSupport.mpr hi
  have hj' := mem_positiveSupport.mpr hj
  have hT : T = R := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hpow)
    linarith only [hc i hi',hc j hj',hr i hi',hr j hj']
  have hzero (l : Fin n) (hl : l ∉ positiveSupport p) : d l = 0 :=
    hz l (le_antisymm (le_of_not_gt (fun h => hl (mem_positiveSupport.mpr h))) (hs.law.1 l))
  have hd' : ∑ l ∈ positiveSupport p, d l = 0 :=
    (Finset.sum_subset (Finset.subset_univ _) (fun l _ hl => hzero l hl)).trans hd
  have he' : ∑ l ∈ positiveSupport p, (p l)^(α-1)*d l = 0 := by
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) ?_) he
    intro l _ hl
    rw [hzero l hl,mul_zero]
  rw [hT]
  apply ht d hd'
  trans ∑ l ∈ positiveSupport p, (z*d l + R*((p l)^(α-1)*d l))
  · apply Finset.sum_congr rfl
    intro l hl
    rw [hr l hl]
    ring
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hd',he']
  ring

end Selection

namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h T η : ℝ}
  {i j : Fin n} {b S U V m p q x : ℝ}

theorem PriceSolution.d16_defects (hs : PriceSolution α h u c) (ha : 1 < α)
    (hm : D16 α u c)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T * (u k)^(α-1))
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u) (hne : i ≠ j)
    (hcard : ((middleLabels (positiveSupport u) i j).card : ℝ) = m)
    (hb : 0 < b) (hS : 0 < S) (hU : 0 < U) (hV : 0 < V) (hM : 0 < m)
    (hT : 0 < T) (hdiff : u i ≠ u j)
    (hx : c i*x - (η + T*b^(α-1))*(1+x) + c j = 0)
    (h1 : u i = b*exp p ∧ deriv (gaussianJ u c) (c i) = u i*U)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b ∧
      deriv (gaussianJ u c) (c k) = u k*S)
    (h3 : u j = b*exp (-q) ∧ deriv (gaussianJ u c) (c j) = u j*V) :
    let β := α-1
    let Λ := T*β*b^β
    exp ((1-β)*q) * (S*exp (β*q)/V - Λ*S) +
      x^2*exp (-((1-β)*p)) * (S*exp (β*(-p))/U - Λ*S) ≤
      (1+x)^2*(Λ*S-1)/m := by
  let w := blockStep u i j m x
  obtain ⟨hw1,hw3,hw2,hz⟩ := block_coordinates hi hj hne m x
  rw [hc i hi,hc j hj] at hx
  obtain ⟨hd,he⟩ := block_tangent hi hj hne hcard hM (fun k hk => (h2 k hk).1) hT hx
  have htest := hs.d16_tangent ha (mem_positiveSupport.mp hi) (mem_positiveSupport.mp hj)
    hdiff hm hc hd he hz
  let f := fun k => (T*(α-1)*(u k)^(α-1-1) -
    1/deriv (gaussianJ u c) (c k))*(w k)^2
  change 0 ≤ ∑ k ∈ positiveSupport u, f k at htest
  have hg := grouped_diagonal hi hj hne f
    (splitDiagonal (α-1) T (b*exp p) U * x^2)
    (splitDiagonal (α-1) T b S * (-((1+x)/m))^2)
    (splitDiagonal (α-1) T (b*exp (-q)) V * 1^2)
    (by dsimp only [f,splitDiagonal]; rw [h1.2,h1.1,show w i = x from hw1])
    (by
      intro k hk
      obtain ⟨hu',hd'⟩ := h2 k hk
      dsimp only [f,splitDiagonal]
      rw [hd',hu',show w k = _ from hw2 k hk])
    (by dsimp only [f,splitDiagonal]; rw [h3.2,h3.1,show w j = 1 from hw3])
  rw [hg,hcard] at htest
  exact split_diagonal_consequence hb hS hU hV hM (α-1) T p q x htest

end Selection

namespace Selection
variable {n : ℕ} {p c : Fin n → ℝ} {α h T η : ℝ} {i j k : Fin n}

theorem PriceSolution.d16_repeat (hs : PriceSolution α h p c) (ha : 1 < α)
    (hi : 0 < p i) (hij : i ≠ j) (he : p i = p j) (hk : p i < p k)
    (hm : D16 α p c)
    (hc : ∀ l ∈ positiveSupport p, c l = η + T*(p l)^(α-1)) :
    1 ≤ T*((α-1)*(p i)^(α-1-1) * deriv (gaussianJ p c) (c i)) := by
  have hj : 0 < p j := he ▸ hi
  have hi' := mem_positiveSupport.mpr hi
  have hj' := mem_positiveSupport.mpr hj
  have hcij : c j = c i := by rw [hc j hj', hc i hi', he]
  let d : Fin n → ℝ := fun l => (if l = i then 1 else 0) - (if l = j then 1 else 0)
  have hd : ∑ l, d l = 0 := by simp [d, Finset.sum_sub_distrib]
  have hd' : ∑ l, (p l)^(α-1) * d l = 0 := by
    simp [d, mul_sub, Finset.sum_sub_distrib, mul_ite, he]
  have hz : ∀ l, p l = 0 → d l = 0 := by
    intro l hl
    have hn : l ≠ i := by rintro rfl; exact hi.ne' hl
    have hn' : l ≠ j := by rintro rfl; exact hj.ne' hl
    simp [d, hn, hn']
  have h := hs.d16_tangent ha hi (hi.trans hk) hk.ne hm hc hd hd' hz
  have hsq (l : Fin n) : d l ^ 2 =
      (if l = i then (1:ℝ) else 0) + (if l = j then 1 else 0) := by
    by_cases hli : l = i
    · subst l
      simp [d, hij]
    by_cases hlj : l = j <;> simp [d, hli, hlj, hij.symm]
  unfold diagonalTest at h
  simp only [hsq, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', if_pos hi', if_pos hj', hcij, ← he] at h
  have hle : 1 / deriv (gaussianJ p c) (c i) ≤ T*(α-1)*(p i)^(α-1-1) := by
    linarith
  linarith [(div_le_iff₀ (gaussianJ_deriv_pos hs.law c (c i))).mp hle]

end Selection