import PathBlock
import PathDiagonal

/-! The defect inequality with no path or Hessian hypotheses. -/
noncomputable section
open Real
namespace Selection
variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h T η : ℝ}
  {i j : Fin n} {b S U V m p q x : ℝ}

theorem PriceSolution.tangent_defects (hs : PriceSolution α h u c) (ha : 1 < α)
    (hm : IsLocalMinOn gaussianWidth
      {z | Law z ∧ entropy α z = h ∧ positiveSupport z = positiveSupport u} u)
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
  have htest := hs.tangent_min ha (mem_positiveSupport.mp hi) (mem_positiveSupport.mp hj)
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
