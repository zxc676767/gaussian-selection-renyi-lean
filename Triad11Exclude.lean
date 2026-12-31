import Triad11Control
import Triad11Entropy

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h d : ℝ}

omit [NeZero n] in
theorem triad11_near_third (hp : Law u) (hs : (positiveSupport u).card = 3)
    (ha : 1 < α) (he : entropy α u = h) (hd : 0 < d) (hh : log 3-d^2/100 ≤ h)
    {i : Fin n} (hi : 0 < u i) : |u i-1/3| ≤ 0.18*d := by
  have hp' := triad11_entropy hp hs ha he hi
  have h2 : |u i-1/3|^2 ≤ (0.18*d)^2 := by
    rw [sq_abs]
    linarith only [hp',hh,sq_nonneg d]
  exact le_of_sq_le_sq h2 (by positivity)

omit [NeZero n] in
theorem PriceSolution.triad11_entropy_cap (hs : PriceSolution α h u c) (hp : Law u)
    (hc : (positiveSupport u).card = 3) (ha : 1 < α) (he : entropy α u = h)
    (hd : 0 < d) (hu : d ≤ 0.01) {j : Fin n} (hj : 0 < u j) (hg : d < -c j) :
    h < log 3-d^2/100 := by
  by_contra! hh
  obtain ⟨i,hi,hi0⟩ := hs.top
  have hj0 := hd.trans hg
  have hx : logGap (gaussianJ u c) (-c j) = log (u i/u j) := by
    rw [logGap,neg_neg,← hi0,← hs.mass i hi,← hs.mass j hj]
  have h1 := (edge_rate hs (mem_positiveSupport.mpr hi) (mem_positiveSupport.mpr hj) hi0
    (neg_neg _).symm hj0 hx).1.trans (log_le_sub_one_of_pos (div_pos hi hj))
  have h2 : 1+9/8*d < u i/u j := by linarith only [h1,hg]
  have h3 := abs_le.mp (triad11_near_third hp hc ha he hd hh hi)
  have h4 := abs_le.mp (triad11_near_third hp hc ha he hd hh hj)
  have hj' : 0.33 < u j := by linarith only [hu,h4.1]
  linarith only [(lt_div_iff₀ hj).mp h2,h3.2,h4.1,mul_lt_mul_of_pos_left hj' hd,hd]

theorem gaussian_triad11_support (ha : 1 < α) (hp : Law u) (he : entropy α u = h)
    (hc : (positiveSupport u).card = 3)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (h3 : 2 < (positiveMasses u).card) :
    h < log 3-0.0000000001 ∧
      ∃ v, PriceSolution α h u v ∧ ∃ i j k, 0 < u j ∧ u j < u k ∧ u k < u i ∧
      0.0001 < -v j ∧ Triad11Points (α-1) (gaussianJ u v) (-v j) := by
  obtain ⟨v,hs,i,j,k,hj,hjk,hki,_,hv,ht⟩ := gaussian_triad11_points ha hp he hm h3
  have hv' (l) (hl : 0 < u l) : v l ∈ Icc (- -v j) 0 := by
    rw [neg_neg]
    exact hv l hl
  have hg := triad11_width hp hc hv' (fun i hi => hs.mass i hi) ht
  have h := hs.triad11_entropy_cap hp hc ha he (by norm_num) (by norm_num) hj hg
  exact ⟨by linarith only [h],v,hs,i,j,k,hj,hjk,hki,hg,ht⟩

theorem gaussian_triad11_local_two (ha : 1 < α) (hp : Law u) (he : entropy α u = h)
    (hc : (positiveSupport u).card = 3)
    (hh : log 3-0.0000000001 ≤ h)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    (positiveMasses u).card ≤ 2 := by
  by_contra! h3
  exact (gaussian_triad11_support ha hp he hc hm h3).1.not_le hh

end Selection
