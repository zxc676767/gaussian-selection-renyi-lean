import Run18TraceSecond

/-! The correction has a unique sign switch in the second derivative.
The strict power factor is sufficient even if the entropy has constant
normalized curvature. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ψ : ℝ → ℝ} {a b : ℝ}

theorem trace18_split (hs : Trace18 ψ) (ha : 1 < a) (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ StrictConcaveOn ℝ (Icc 0 b) (trace18F ψ a c) ∧
      StrictConvexOn ℝ (Icc b 1) (trace18F ψ a c) := by
  let r := fun x : ℝ => -x * deriv (deriv ψ) x
  let s := fun x : ℝ => a*(a-1)*x^(a-1)
  have hp := sub_pos.mpr ha
  have ha' := zero_lt_one.trans ha
  have hb' := hb.1
  have hr : 0 < r b := mul_pos_of_neg_of_neg (neg_neg_of_pos hb.1) (hs.neg b hb)
  have hm : StrictMonoOn s (Ioo 0 1) := by
    intro x hx y _ h
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.1.le h hp) (mul_pos ha' hp)
  have hd : 0 < s b := by unfold s; positivity
  let c := r b / s b
  have hc : 0 < c := div_pos hr hd
  have he : c*s b = r b := div_mul_cancel₀ _ hd.ne'
  have ht := trace18_cont hs ha c
  refine ⟨c,hc,?_,?_⟩
  · apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
      (ht.mono (Icc_subset_Icc_right hb.2.le))
    rw [interior_Icc]
    intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans hb.2⟩
    have h : c*s x < r x := (mul_lt_mul_of_pos_left (hm hx' hb hx.2) hc).trans_le
      (he.trans_le (hs.order hx' hb hx.2.le))
    have hk : x * deriv (deriv (trace18F ψ a c)) x < 0 :=
      (trace18_second hs hx' a c).trans_lt (sub_neg.mpr h)
    exact neg_of_mul_neg_right hk hx.1.le
  · apply strictConvexOn_of_deriv2_pos (convex_Icc _ _)
      (ht.mono (Icc_subset_Icc_left hb.1.le))
    rw [interior_Icc]
    intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hb.1.trans hx.1,hx.2⟩
    have h : r x < c*s x := (hs.order hb hx' hx.1.le).trans_lt
      (he.symm.trans_lt (mul_lt_mul_of_pos_left (hm hb hx' hx.1) hc))
    have hk : 0 < x * deriv (deriv (trace18F ψ a c)) x :=
      (sub_pos.mpr h).trans_eq (trace18_second hs hx' a c).symm
    exact pos_of_mul_pos_right hk hx'.1.le

end Selection
