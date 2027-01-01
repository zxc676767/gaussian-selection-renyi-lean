import Min12Closed
import Min12Ordered
import Hessian12Closed

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {x y t r s : ℝ}

set_option maxHeartbeats 700000 in
theorem min12_hess_gap (a b c e f g t : ℝ) (hx : 0 < x) (hy : 0 < y) :
    hess12Gap a b c e f g x y t = -min12Sym a b c x y e f g t := by
  have he (r s : ℝ) : r-(r-s)/(x+y)*(2*y+x) = s-y*((r-s)/(x+y)) := by
    have hp := add_pos hx hy
    field_simp
    ring
  dsimp only [hess12Gap,hess12D,hess12S,min12Sym]
  rw [he]
  ring

theorem min12_hess_test (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    hess12Test x y t = -min12Witness x y t / (x*y*(x+y))^2 := by
  rw [hess12Test,min12_hess_gap _ _ _ _ _ _ _ hx hy,min12Witness]

theorem min12_hess_trial (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    0 < hess12Test x y t ↔ Min12Trial x y t < 0 := by
  obtain ⟨hc,hcb,hba,_⟩ := min12_ordered hx hy
  have hB := rpow_pos_of_pos (hc.trans hcb) t
  have hh : t*Min12Trial x y t*(min12B x y)^t = min12Witness x y t :=
    min12_symmetric hba hcb hc hx hy ht _ _ _
  rw [min12_hess_test hx hy,←hh,lt_div_iff₀ (by positivity),zero_mul,neg_pos]
  exact ⟨fun h => neg_of_mul_neg_right (neg_of_mul_neg_left h hB.le) ht.le,
    fun h => mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht h) hB⟩

/-- Positive superlevel at zero is an interval on (0,1]. This applies
to all positive gaps, including pairs admitting no stationary order. -/
theorem min12_hess_interval (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (hs : s ≤ 1) (ht : t ∈ Icc r s)
    (hr' : 0 < hess12Test x y r) (hs' : 0 < hess12Test x y s) :
    0 < hess12Test x y t := by
  rcases ht.1.eq_or_lt with h|h
  · rwa [←h]
  rcases ht.2.eq_or_lt with h'|h'
  · rwa [h']
  obtain ⟨hc,hcb,hba,hl⟩ := min12_ordered hx hy
  obtain ⟨he,hf,hg⟩ := min12_positive_edges x y
  have ht' := hr.trans h
  apply (min12_hess_trial hx hy ht').mpr
  exact min12_pair hba hcb hc hx hy (min12_det_pos he hf hg) hl hr hs
    ((min12_hess_trial hx hy hr).mp hr') ((min12_hess_trial hx hy (ht'.trans h')).mp hs')
    ⟨h,h'⟩

def Min12Endpoints (r s : ℝ) : Prop :=
  ∀ x ∈ Ioc (0:ℝ) (23/12), ∀ y ∈ Ioc (0:ℝ) 4,
    0 < hess12Test x y r ∧ 0 < hess12Test x y s

theorem min12_hess_endpoints (hr : 0 < r) (hl : r ≤ 1/14)
    (hs : s ≤ 1) (hu : 1/4 ≤ s) (h : Min12Endpoints r s) : Hess12Positive := by
  intro x hx y hy t ht
  obtain ⟨h₁,h₂⟩ := h x hx y hy
  exact min12_hess_interval hx.1 hy.1 hr hs ⟨hl.trans ht.1,ht.2.trans hu⟩ h₁ h₂

theorem min12_hess_iff : Hess12Positive ↔ Min12Endpoints (1/14) (1/4) := by
  refine ⟨fun h x hx y hy => ⟨h x hx y hy _ ?_,h x hx y hy _ ?_⟩,
    min12_hess_endpoints (by norm_num) le_rfl (by norm_num) le_rfl⟩ <;> norm_num [mem_Icc]

theorem min12_hess_dyadic (h : Min12Endpoints (1/16) (1/4)) : Hess12Positive :=
  min12_hess_endpoints (by norm_num) (by norm_num) (by norm_num) le_rfl h

end Selection
