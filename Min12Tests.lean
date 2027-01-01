import Min12Station
import Min12Region
import Min12Segment
import Min12Complete

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

/-- Four endpoint tests eliminate the unknown Rényi order.
The last two tests bound the curvature of the first two tests. -/
def Min12EndTest (x y : ℝ) :=
  let a := min12A x y
  let b := min12B x y
  let c := min12C x y
  let e := min12X x y
  let f := min12Y x y
  let g := min12Z x y
  let D := min12Det e f g
  Min12Ends (D*(y^2/a)) (D*(x^2/c)) (D*((x+y)^2/b))
    (min12U e f g x y) (min12V e f g x y) (log (a/b)) (log (b/c))

def Min12Trial (x y β : ℝ) :=
  let e := min12X x y
  let f := min12Y x y
  let g := min12Z x y
  min12Trial (min12A x y) (min12B x y) (min12C x y)
    x y e f g (min12U e f g x y) (min12V e f g x y) β

def Min12Check (x y : ℝ) :=
  Min12Rational (min12A x y) (min12B x y) (min12C x y) x y
    (min12X x y) (min12Y x y) (min12Z x y)

variable {x y β : ℝ}

theorem min12_end_test (hr : Min12Region x y) (ht : β ∈ Icc (1/14:ℝ) (1/4))
    (hh : Min12EndTest x y) : Min12Trial x y β < 0 := by
  obtain ⟨hx,_,hy,_,hc',hcb,hba,_⟩ := hr
  have hc : 0 < min12C x y := by linarith only [hc']
  have hb := hc.trans hcb
  have ha := hb.trans hba
  obtain ⟨he,hf,hg⟩ := min12_positive_edges x y
  have hd := min12_det_pos he hf hg
  exact min12_ends_neg (mul_nonneg hd.le (div_nonneg (sq_nonneg y) ha.le))
    (mul_nonneg hd.le (div_nonneg (sq_nonneg x) hc.le))
    (log_pos ((one_lt_div hb).mpr hba)) (log_pos ((one_lt_div hc).mpr hcb)) hh ht

theorem min12_value_iff (hr : Min12Region x y)
    (ht : β ∈ Icc (1/14:ℝ) (1/4))
    (hz : min12Score (min12A x y) (min12B x y) (min12C x y) x y β = 0) :
    Min12Check x y ↔ Min12Trial x y β < 0 := by
  obtain ⟨hx,_,hy,_,hc',hcb,hba,_⟩ := hr
  have hc : 0 < min12C x y := by linarith only [hc']
  have hb := hc.trans hcb
  have hβ : 0 < β := by linarith only [ht.1]
  have hL := min12_lambda_pos hx (log_pos ((one_lt_div hb).mpr hba)) hβ
  rw [Min12Check,min12_rational_iff hba hb hc hx hy hβ (by linarith only [ht.2]) hz]
  have hi : min12Lambda x (log (min12A x y/min12B x y)) β * Min12Trial x y β =
      -min12Surplus (min12A x y) (min12B x y) (min12C x y) x y β :=
    min12_trial_identity hba hcb hc hx hβ hz (min12_canonical _ _ _ _ _)
  exact ⟨fun h => neg_of_mul_neg_right (hi.trans_lt (neg_neg_of_pos h)) hL.le,
    fun h => neg_lt_zero.mp (hi.symm.trans_lt (mul_neg_of_pos_of_neg hL h))⟩

theorem min12_restrictions (hr : Min12Region x y) (ht : β ∈ Icc (1/14:ℝ) (1/4))
    (hh : Min12Necessary (min12A x y) (min12B x y) (min12C x y) x y β) :
    ¬Min12Check x y ∧ 0 ≤ Min12Trial x y β ∧ ¬Min12EndTest x y := by
  have hn : ¬Min12Check x y := by
    intro hk
    obtain ⟨hx,_,hy,_,hc',hcb,hba,_⟩ := hr
    have hc : 0 < min12C x y := by linarith only [hc']
    have hb := hc.trans hcb
    obtain ⟨d,hd,hs,hl⟩ := min12_rational_valid (hb.trans hba) hb hc hx hy hk
    exact hl.not_le (hh.2 d hd hs.le)
  have hv := le_of_not_gt fun h => hn ((min12_value_iff hr ht hh.1).mpr h)
  exact ⟨hn,hv,fun he => hv.not_lt (min12_end_test hr ht he)⟩

end Selection
