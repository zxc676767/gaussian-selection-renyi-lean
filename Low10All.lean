import Slide10Reduction
import Low10Moment
import Low10Product
import Short9Axis

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {x α h : ℝ}

/-- The same positive constant applies in all dimensions, conditional only
on the single-power ray test. -/
theorem low10_margin (ht : Slide10Test) :
    ∃ ε > (0:ℝ), ∀ {m : ℕ} {u w : Fin m → ℝ} {y : ℝ}, Law u →
      (∀ j, 0 < u j → w j ≤ 0) → (∃ i, 0 < u i ∧ w i = 0) →
      0 ≤ y → gaussianM u w y ≤ 5 →
      gaussianM u w y*deriv (deriv (gaussianM u w)) y + ε*gaussianM u w y ≤
        2*(deriv (gaussianM u w) y)^2 := by
  obtain ⟨ε,hε,hb⟩ := slide10_uniform_iff.mp ht
  refine ⟨ε,hε,?_⟩
  rintro m u w y hu hw ⟨i,hi,he⟩ hy hm
  have hq := low10_law hu hw hi he hy hm
  have hd := mul_le_mul_of_nonneg_left (hb _ _ hq) (gaussianM_pos hu w y).le
  rw [low10_equation hu w y (low10_density hi he y)] at hd
  linarith only [hd]

theorem PriceSolution.low10_three (hs : PriceSolution α h p v) (ha : 1 < α)
    (ht : Slide10Test) : (positiveMasses p).card ≤ 3 := by
  by_contra! hn
  obtain ⟨_,_,_,t,hy,_,hm,_,_,_,_,_,_,hb⟩ := hs.short9_axis_window ha hn
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨ε,hε,hh⟩ := low10_margin ht
  have he := hh hs.law (fun i hi => (hv i hi).1) hs.top hy.le hm.le
  linarith only [hb,he,mul_pos hε (gaussianM_pos hs.law v t)]

theorem gaussian_low10_three [NeZero n] (ha : 1 < α) (hp : Law p)
    (he : entropy α p = h) (ht : Slide10Test)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ∨
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 := by
  rcases hm with hm|hm
  · obtain ⟨v,hs⟩ := min_solution ha hp he hm
    exact hs.low10_three ha ht
  rcases ((entropy_nonneg hp ha).trans_eq he).eq_or_lt with h0|hh
  · exact (near_entropy_endpoint ha hp he (Or.inl h0.symm)).trans (by decide)
  rcases (he.symm.trans_le (entropy_le_log hp ha)).eq_or_lt with hu|hu
  · exact (near_entropy_endpoint ha hp he (Or.inr hu)).trans (by decide)
  obtain ⟨v,hs,_⟩ := max_solution ha hh hu hp he hm
  exact hs.low10_three ha ht

end Selection
