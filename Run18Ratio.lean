import Run18GapSystem

/-! Strict ordering of power-gap ratios. The determinant has a
fixed orientation for arbitrary positive nodes and exponents. -/
noncomputable section
open Real Set
namespace Selection

def arc18Det (a b c r s : ℝ) :=
  (a^s-b^s)*(b^r-c^r) - (a^r-b^r)*(b^s-c^s)

variable {a b c r s : ℝ}

theorem arc18_secant (hb : 0 < b) (ha : b < a) (hr : 0 < r) (hs : r < s) :
    ∃ v ∈ Ioo b a, s*v^(s-r) = ((a^s-b^s)/(a^r-b^r))*r := by
  have hA : 0 < a^r-b^r := sub_pos.mpr (Real.rpow_lt_rpow hb.le ha hr)
  let P := (a^s-b^s)/(a^r-b^r)
  have he : P*(a^r-b^r) = a^s-b^s := div_mul_cancel₀ _ hA.ne'
  have hh : arc18Error r s s P 0 b = arc18Error r s s P 0 a := by
    unfold arc18Error
    linarith only [he]
  obtain ⟨v,hv,ht⟩ := arc18_between hr (hr.trans hs) (hr.trans hs) hb ha hh
  refine ⟨v,hv,?_⟩
  simp only [arc18Bend,zero_mul,sub_zero,sub_eq_zero] at ht
  exact ht

theorem arc18_orientation (hc : 0 < c) (hb : c < b) (ha : b < a)
    (hr : 0 < r) (hs : r < s) : 0 < arc18Det a b c r s := by
  obtain ⟨u,hu,hU⟩ := arc18_secant hc hb hr hs
  obtain ⟨v,hv,hV⟩ := arc18_secant (hc.trans hb) ha hr hs
  have hx := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hc.trans hu.1).le
    (hu.2.trans hv.1) (sub_pos.mpr hs)) (hr.trans hs)
  rw [hU,hV] at hx
  have hB := sub_pos.mpr (Real.rpow_lt_rpow hc.le hb hr)
  have hA := sub_pos.mpr (Real.rpow_lt_rpow (hc.trans hb).le ha hr)
  have h := (div_lt_div_iff₀ hB hA).mp (lt_of_mul_lt_mul_right hx hr.le)
  unfold arc18Det
  rw [mul_comm (a^r-b^r)]
  exact sub_pos.mpr h

theorem arc18_ratio (hc : 0 < c) (hb : c < b) (ha : b < a) :
    StrictMonoOn (fun t : ℝ => (a^t-b^t)/(b^t-c^t)) (Ioi 0) := by
  intro r hr s hs hrs
  have hB := sub_pos.mpr (Real.rpow_lt_rpow hc.le hb hr)
  have hC := sub_pos.mpr (Real.rpow_lt_rpow hc.le hb hs)
  exact (div_lt_div_iff₀ hB hC).mpr (sub_pos.mp (arc18_orientation hc hb ha hr hrs))

end Selection
