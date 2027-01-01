import Run18Ratio

/-! Closed form of both interpolation weights. No restriction on the
top node is needed for positivity of either weight. -/
noncomputable section
open Real Set
namespace Selection

def arc18L (a b c r t s : ℝ) := arc18Det a b c t s / arc18Det a b c r s
def arc18R (a b c r t s : ℝ) := arc18Det a b c r t / arc18Det a b c r s

variable {a b c r s t : ℝ}

theorem arc18_fit (hc : 0 < c) (hb : c < b) (ha : b < a)
    (hr : 0 < r) (ht : r < t) (hs : t < s) :
    let p := arc18L a b c r t s
    let q := arc18R a b c r t s
    0 < p ∧ 0 < q ∧ p*(a^r-b^r)+q*(a^s-b^s) = a^t-b^t ∧
      p*(b^r-c^r)+q*(b^s-c^s) = b^t-c^t := by
  have hd := arc18_orientation hc hb ha hr (ht.trans hs)
  refine ⟨div_pos (arc18_orientation hc hb ha (hr.trans ht) hs) hd,
    div_pos (arc18_orientation hc hb ha hr ht) hd,?_,?_⟩
  all_goals
    dsimp only [arc18L,arc18R]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff hd.ne']
    unfold arc18Det
    ring

theorem arc18_gain (hc : 0 < c) (hb : c < b) (ha : b < a) (ha' : a ≤ 1)
    (hr : 0 < r) (ht : r < t) (hs : t < s) :
    1 < arc18L a b c r t s + arc18R a b c r t s := by
  obtain ⟨_,_,he,hf⟩ := arc18_fit hc hb ha hr ht hs
  refine arc18_total hc hb ha ha' hr ht hs ?_ ?_
  · unfold arc18Error
    linarith only [hf]
  unfold arc18Error
  linarith only [he]

end Selection
