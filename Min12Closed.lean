import Min12Pair
import Min12Summary

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

def min12Witness (x y t : ℝ) :=
  min12Sym (min12A x y) (min12B x y) (min12C x y) x y
    (min12X x y) (min12Y x y) (min12Z x y) t

variable {x y t : ℝ}

theorem min12_witness_neg (hr : Min12Region x y) (ht : 0 < t) :
    min12Witness x y t < 0 ↔ Min12Trial x y t < 0 := by
  obtain ⟨hx,_,hy,_,hc',hcb,hba,_⟩ := hr
  have hc : 0 < min12C x y := by linarith only [hc']
  have hb := hc.trans hcb
  have hB := rpow_pos_of_pos hb t
  have hh : t*Min12Trial x y t*(min12B x y)^t = min12Witness x y t :=
    min12_symmetric hba hcb hc hx hy ht _ _ _
  rw [← hh]
  exact ⟨fun h => neg_of_mul_neg_right (neg_of_mul_neg_left h hB.le) ht.le,
    fun h => mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht h) hB⟩

theorem min12_pair_negative {r s : ℝ} (hr : Min12Region x y)
    (hl : y*log (min12A x y/min12B x y) < x*log (min12B x y/min12C x y))
    (h₁ : 0 < r) (h₂ : s ≤ 1) (ht : t ∈ Ioo r s)
    (hr' : Min12Trial x y r < 0) (hs' : Min12Trial x y s < 0) :
    Min12Trial x y t < 0 := by
  obtain ⟨hx,_,hy,_,hc',hcb,hba,_⟩ := hr
  have hc : 0 < min12C x y := by linarith only [hc']
  obtain ⟨he,hf,hg⟩ := min12_positive_edges x y
  exact min12_pair hba hcb hc hx hy (min12_det_pos he hf hg) hl h₁ h₂ hr' hs' ht

open SharpGap

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

/-- In all dimensions and for every order above one, a failure of the
two-level assertion forces one of two *fixed-order* witnesses to fail. -/
theorem gaussian_min12_pair (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p)
    (h3 : 2 < (positiveMasses p).card) :
    α ∈ Ioo (1+1/14) triadOrder ∧ (positiveSupport p).card = 3 ∧
      ∃ x y, Min12Region x y ∧
        y*log (min12A x y/min12B x y) < x*log (min12B x y/min12C x y) ∧
        (0 ≤ min12Witness x y (1/14) ∨ 0 ≤ min12Witness x y (1/4)) := by
  obtain ⟨ht,hn,x,y,hr,_,_,hh,_,_,hv,_⟩ := gaussian_min12_remaining ha hp he hm h3
  have hr' := hr
  obtain ⟨hx,_,hy,_,hc',hcb,hba,_⟩ := hr'
  have hc : 0 < min12C x y := by linarith only [hc']
  have hl := min12_log_order hx hy (log_pos ((one_lt_div (hc.trans hcb)).mpr hba))
    (sub_pos.mpr ha) hh.1
  refine ⟨ht,hn,x,y,hr,hl,?_⟩
  by_contra! h'
  exact hv.not_lt (min12_pair_negative hr hl (by norm_num : (0:ℝ) < 1/14)
    (by norm_num : (1:ℝ)/4 ≤ 1)
    ⟨by linarith only [ht.1],by linarith only [ht.2,triad_interval.2]⟩
    ((min12_witness_neg hr (by norm_num)).mp h'.1) ((min12_witness_neg hr (by norm_num)).mp h'.2))

theorem gaussian_min12_two
    (hc : ∀ x y, Min12Region x y →
      min12Witness x y (1/14) < 0 ∧ min12Witness x y (1/4) < 0)
    (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) :
    (positiveMasses p).card ≤ 2 := by
  by_contra! h3
  obtain ⟨_,_,x,y,hr,_,hv⟩ := gaussian_min12_pair ha hp he hm h3
  exact hv.elim (hc x y hr).1.not_le (hc x y hr).2.not_le

end Selection
