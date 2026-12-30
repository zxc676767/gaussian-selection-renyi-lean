import NearTiny
import NearDelete

/-! A two-level window at high entropy for orders close to one. -/
noncomputable section
open Real Set
namespace Selection

def nearThreshold (n : ℕ) (α D : ℝ) :=
  log ((n:ℝ)-1) - α/(α-1)*log (1-exp (-D))

variable {n : ℕ} {p c : Fin n → ℝ} {α h D : ℝ}

theorem PriceSolution.near_high (hs : PriceSolution α h p c)
    (ha : 1 < α) (hn : 1 < n) (hr : NearExtremaRange α n)
    (hd : 0 < D) (hl : (α-1)*(2+(8/3)*log (2*(n:ℝ))+2*D) ≤ 1/10)
    (hh : nearThreshold n α D ≤ h) : (positiveMasses p).card ≤ 2 := by
  by_contra! h3
  obtain ⟨j,_,hj⟩ := hs.near_tiny ha hr hl h3
  exact (not_lt_of_ge (hh.trans_eq hs.level.symm)) (near_delete hs.law ha hd hj hn)

variable [NeZero n]

theorem gaussian_near_high (ha : 1 < α) (hn : 1 < n)
    (hp : Law p) (he : entropy α p = h) (hr : NearExtremaRange α n)
    (hd : 0 < D) (hl : (α-1)*(2+(8/3)*log (2*(n:ℝ))+2*D) ≤ 1/10)
    (hh : nearThreshold n α D ≤ h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ∨
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 := by
  rcases hm with hm|hm
  · obtain ⟨v,hs⟩ := min_solution ha hp he hm
    exact hs.near_high ha hn hr hd hl hh
  rcases ((entropy_nonneg hp ha).trans_eq he).eq_or_lt with h0|hh0
  · exact (near_entropy_endpoint ha hp he (Or.inl h0.symm)).trans (by decide)
  rcases (he.symm.trans_le (entropy_le_log hp ha)).eq_or_lt with hu|hu
  · exact (near_entropy_endpoint ha hp he (Or.inr hu)).trans (by decide)
  obtain ⟨v,hs,_⟩ := max_solution ha hh0 hu hp he hm
  exact hs.near_high ha hn hr hd hl hh

theorem gaussian_near_high_log (ha : 1 < α) (hn : 1 < n)
    (hp : Law p) (he : entropy α p = h)
    (hl : (α-1)*(2+(8/3)*log (2*(n:ℝ))) ≤ 1/250)
    (hh : nearThreshold n α (6/(125*(α-1))) ≤ h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ∨
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 := by
  have hb := sub_pos.mpr ha
  refine gaussian_near_high ha hn hp he (Or.inl hl) (by positivity) ?_ hh hm
  have hc : (α-1)*(2*(6/(125*(α-1)))) = 12/125 := by field_simp; ring
  linarith only [hl,hc]

end Selection
