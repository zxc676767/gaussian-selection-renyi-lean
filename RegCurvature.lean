import ProfileRate
import ProfileRolle
import ShortMoment
import MomentShortIntegral

/-! Curvature in the logarithmic coordinate. Only the open interval
between the two outer prices enters the criterion. Keeping the square
term permits some negative curvature of the reciprocal score. -/
noncomputable section
open Set Real
namespace Selection

def regMargin (M : ℝ → ℝ) (β s : ℝ) : ℝ :=
  2*(deriv M s)^2 + (β*(M s)^2-deriv M s)^2 - M s*deriv (deriv M) s

theorem reg_margin_pos {m c v β : ℝ} (hm : 0 < m)
    (h : 0 < 2*c^2 + (β*m^2-c)^2 - m*v) :
    0 < (β-c/m^2)^2 + (2*c^2-m*v)/m^4 := by
  apply pos_of_mul_pos_left _ (pow_pos hm 4).le
  have he : ((β-c/m^2)^2 + (2*c^2-m*v)/m^4)*m^4 =
      2*c^2 + (β*m^2-c)^2 - m*v := by
    field_simp
    ring
  rw [he]
  exact h

variable {n : ℕ} {u c : Fin n → ℝ} {x y p q β : ℝ}

theorem reg_convex (hu : Law u) (hx : 0 < x) (hy : 0 < y)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (hreg : ∀ s ∈ Ioo 0 (x+y), 0 < regMargin (gaussianM u c) β s) :
    StrictConvexOn ℝ (Icc (-p) q) (scoreCurve u c β x (backMap u c x)) := by
  let M := gaussianM u c
  let a := backMap u c x
  let f := scoreCurve u c β x a
  let g := fun t => β - deriv M (a t) / (M (a t))^2
  have ha0 : a (-p) = 0 := backMap_at hu c x _ _ (by
    rw [logGap_zero _ (gaussianJ_pos hu c 0),hl,neg_add_cancel])
  have ha2 : a q = x+y := backMap_at hu c x _ _ (by linarith only [hr])
  have ha (t) (ht : t ∈ Icc (-p) q) : HasDerivAt a (1 / M (a t)) t :=
    backMap_deriv hu c hx hy hl hr t ht
  have hfa (t) (ht : t ∈ Icc (-p) q) : HasDerivAt f (f t*g t) t :=
    (scoreCurve_back hu c β x a t (ha t ht)).2
  have hga (t) (ht : t ∈ Icc (-p) q) : HasDerivAt g
      ((2*(deriv M (a t))^2 - M (a t)*deriv (deriv M) (a t)) / (M (a t))^4) t :=
    profile_rate_deriv hu c β a t (ha t ht)
  have hma : StrictMonoOn a (Icc (-p) q) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (ha t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(ha t (interior_subset ht)).deriv]
    exact one_div_pos.mpr (gaussianM_pos hu c _)
  have hmg : StrictMonoOn (fun t => f t*g t) (Icc (-p) q) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => ((hfa t ht).mul (hga t ht)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    have hi := Ioo_subset_Icc_self ht
    have hup := (ht.1.trans ht.2).le
    have hin : a t ∈ Ioo 0 (x+y) := by
      rw [← ha0,← ha2]
      exact ⟨hma (left_mem_Icc.mpr hup) hi ht.1, hma hi (right_mem_Icc.mpr hup) ht.2⟩
    rw [((hfa t hi).mul (hga t hi)).deriv, mul_assoc,← sq,← mul_add]
    exact mul_pos (div_pos (mul_pos (gaussianM_pos hu c x) (exp_pos _)) (gaussianM_pos hu c _))
      (reg_margin_pos (gaussianM_pos hu c _) (hreg _ hin))
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _)
    (fun t ht => (hfa t ht).continuousAt.continuousWithinAt)
  intro s hs t ht hst
  have hi := interior_subset hs
  have hj := interior_subset ht
  rw [(hfa s hi).deriv,(hfa t hj).deriv]
  exact hmg hi hj hst

/-- A point obstructing strict convexity must also fail the cut test
with an extra square. -/
theorem reg_cut_failure (hu : Law u) (c : Fin n → ℝ) {s : ℝ}
    (h : regMargin (gaussianM u c) β s ≤ 0) :
    let M := gaussianM u c
    let J := gaussianJ u c
    J (-s)*(((M s)^2-deriv M s)*((M s)^2-2*deriv M s) +
      (β*(M s)^2-deriv M s)^2) < M s*shortThirdCap u c (-s) := by
  intro M J
  have hJ : 0 < J (-s) := gaussianJ_pos hu c _
  have hM : 0 < M s := gaussianM_pos hu c _
  unfold regMargin at h
  rw [gaussianM_second_formula hu] at h
  have h' : ((M s)^2-deriv M s)*((M s)^2-2*deriv M s) +
      (β*(M s)^2-deriv M s)^2 ≤ M s*(deriv (deriv (deriv J)) (-s)/J (-s)) := by
    unfold M J
    linarith only [h]
  rw [← mul_div_assoc,le_div_iff₀ hJ,mul_comm _ (J (-s))] at h'
  exact h'.trans_lt (mul_lt_mul_of_pos_left (gaussianJ_third_cuts hu c (-s)) hM)

end Selection
