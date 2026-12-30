import VariationThree
import VariationGaussian

/-! The three-level test on a face with singleton extremes. -/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace Selection
variable {n : ℕ}

def middleLabels (s : Finset (Fin n)) (i j : Fin n) := (s.erase i).erase j

theorem grouped_diagonal {s : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (f : Fin n → ℝ) (a b c : ℝ) (h1 : f i = a)
    (h2 : ∀ k ∈ middleLabels s i j, f k = b) (h3 : f j = c) :
    ∑ k ∈ s, f k = a + ((middleLabels s i j).card : ℝ)*b + c := by
  have hm : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hne.symm,hj⟩
  have hmid : ∑ k ∈ middleLabels s i j, f k = ((middleLabels s i j).card : ℝ)*b := by
    calc
      _ = ∑ _ ∈ middleLabels s i j, b := Finset.sum_congr rfl h2
      _ = _ := by simp
  rw [← Finset.add_sum_erase _ f hi, ← Finset.add_sum_erase _ f hm,h1,h3]
  unfold middleLabels at hmid
  rw [hmid]
  unfold middleLabels
  ring

variable [NeZero n] {c : Fin n → ℝ} {r : Fin n → Fin n}
  {u w : ℝ → Fin n → ℝ} {α h T η H : ℝ} {D : ℝ → ℝ}
  {i j : Fin n} {b S U V m p q x : ℝ}


theorem PriceSolution.variation_defects (hs : PriceSolution α h (u 0) c)
    (hr : Active (u 0) r) (ha : 1 < α)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport (u 0)} (u 0))
    (hu : ContinuousAt u 0)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), Law (u t) ∧ entropy α (u t) = h ∧
      positiveSupport (u t) = positiveSupport (u 0))
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ positiveSupport (u 0),
      HasDerivAt (fun z => u z i) (w t i) t)
    (hw : ∀ i ∈ positiveSupport (u 0), ContinuousAt (fun z => w z i) 0)
    (hc : ∀ i ∈ positiveSupport (u 0), c i = η + T * (u 0 i)^(α-1))
    (hD : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (variationB r c
      (diagonalDirection (u 0) c (w 0))) (D t) t)
    (hH : HasDerivAt D H 0)
    (hupper : H ≤ ∑ i ∈ positiveSupport (u 0), deriv (gaussianJ (u 0) c) (c i) *
      (diagonalDirection (u 0) c (w 0) i)^2)
    (hi : i ∈ positiveSupport (u 0)) (hj : j ∈ positiveSupport (u 0)) (hne : i ≠ j)
    (hcard : ((middleLabels (positiveSupport (u 0)) i j).card : ℝ) = m)
    (hb : 0 < b) (hS : 0 < S) (hU : 0 < U) (hV : 0 < V) (hM : 0 < m)
    (h1 : u 0 i = b*exp p ∧ deriv (gaussianJ (u 0) c) (c i) = u 0 i*U ∧ w 0 i = x)
    (h2 : ∀ k ∈ middleLabels (positiveSupport (u 0)) i j, u 0 k = b ∧
      deriv (gaussianJ (u 0) c) (c k) = u 0 k*S ∧ w 0 k = -((1+x)/m))
    (h3 : u 0 j = b*exp (-q) ∧ deriv (gaussianJ (u 0) c) (c j) = u 0 j*V ∧ w 0 j = 1) :
    let β := α-1
    let Λ := T*β*b^β
    exp ((1-β)*q) * (S*exp (β*q)/V - Λ*S) +
      x^2*exp (-((1-β)*p)) * (S*exp (β*(-p))/U - Λ*S) ≤
      (1+x)^2*(Λ*S-1)/m := by
  have htest := hs.variation_diagonal hr ha hm hu hf hd hw hc hD hH hupper
  let f := fun k => (T*(α-1)*(u 0 k)^(α-1-1) -
    1/deriv (gaussianJ (u 0) c) (c k))*(w 0 k)^2
  change 0 ≤ ∑ k ∈ positiveSupport (u 0), f k at htest
  have he := grouped_diagonal hi hj hne f
    (splitDiagonal (α-1) T (b*exp p) U * x^2)
    (splitDiagonal (α-1) T b S * (-((1+x)/m))^2)
    (splitDiagonal (α-1) T (b*exp (-q)) V * 1^2)
    (by dsimp only [f,splitDiagonal]; rw [h1.2.1,h1.1,h1.2.2])
    (by
      intro k hk
      obtain ⟨hu',hd',hw'⟩ := h2 k hk
      dsimp only [f,splitDiagonal]
      rw [hd',hu',hw'])
    (by dsimp only [f,splitDiagonal]; rw [h3.2.1,h3.1,h3.2.2])
  rw [he,hcard] at htest
  exact split_diagonal_consequence hb hS hU hV hM (α-1) T p q x htest

end Selection
