import Min12Flag
import Min12Rational

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {a b c x y u v d β : ℝ}

theorem min12_upper_pair (hx : 0 < x) (hy : 0 < y) (h : y*(u-1)+x*(v-1) < 0) :
    ∃ s t : ℚ, u < (s:ℝ) ∧ v < (t:ℝ) ∧ y*((s:ℝ)-1)+x*((t:ℝ)-1) < 0 := by
  let δ := -(y*(u-1)+x*(v-1))/2
  have hδ : 0 < δ := div_pos (neg_pos.mpr h) (by norm_num)
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (lt_add_of_pos_right u (div_pos hδ hy))
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (lt_add_of_pos_right v (div_pos hδ hx))
  have h1 := (lt_div_iff₀ hy).mp (show (s:ℝ)-u < δ/y by linarith only [hs'])
  have h2 := (lt_div_iff₀ hx).mp (show (t:ℝ)-v < δ/x by linarith only [ht'])
  refine ⟨s,t,hs,ht,?_⟩
  unfold δ at h1 h2
  linarith only [h1,h2]

set_option maxHeartbeats 850000 in
theorem min12_flag_exists (ha : b < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) {d : ℚ} (hd : 0 < (d:ℝ))
    (hs : min12Score a b c x y d < 0) (hl : 0 < min12Surplus a b c x y d) :
    Min12Rational a b c x y (min12X x y) (min12Y x y) (min12Z x y) := by
  obtain ⟨m,n,hm,hn,he⟩ := min12_rat_div hd
  let u := exp ((d:ℝ)*log (a/b))
  let v := exp ((d:ℝ)*log (c/b))
  have ha' := hb.trans ha
  have hu : 1 < u := one_lt_exp_iff.mpr (mul_pos hd (log_pos ((one_lt_div hb).mpr ha)))
  have hv : 0 < v := exp_pos _
  rw [min12Score,min12Signal,← log_inv,inv_div] at hs
  obtain ⟨s,t,hs',ht',hw⟩ := min12_upper_pair hx hy hs
  let F := fun r => min12Polynomial a b c x y (min12X x y) (min12Y x y) (min12Z x y) r m n
  have hf : ContinuousAt F u := by unfold F min12Polynomial;fun_prop
  have hh : 0 < F u := (min12_polynomial_pos ha' hb hc hu hn he).mpr hl
  obtain ⟨r,hr,hr',hg⟩ := min12_rat_left hu hf hh
  have h1 : u^n*b^m = a^m := min12_power_exact ha' hb hn he
  have h2 : v^n*b^m = c^m := min12_power_exact hc hb hn he
  have hp : 0 < b^m := pow_pos hb _
  refine ⟨m,n,r,s,t,hm,hn,hr,(zero_lt_one.trans hu).trans hs',hv.trans ht',?_,?_,?_,hw,hg⟩
  · exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hr' (zero_le_one.trans hr.le) hn.ne') hp).trans_eq h1
  · exact h1.symm.trans_lt (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hs' (zero_le_one.trans hu.le) hn.ne') hp)
  exact h2.symm.trans_lt (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ht' hv.le hn.ne') hp)

theorem min12_rational_iff (ha : b < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hβ : 0 < β) (hu : β ≤ 1)
    (hz : min12Score a b c x y β = 0) :
    Min12Rational a b c x y (min12X x y) (min12Y x y) (min12Z x y) ↔
      0 < min12Surplus a b c x y β := by
  have hp := log_pos ((one_lt_div hb).mpr ha)
  constructor
  · intro hf
    obtain ⟨d,hd,hs,hl⟩ := min12_rational_valid (hb.trans ha) hb hc hx hy hf
    have hdβ := min12_signal_order hp hx hy hβ hz hs.le
    obtain ⟨he,hf',hg⟩ := min12_positive_edges x y
    exact hl.trans_le (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (min12_loss_mono ha hb hc hx hy hd hdβ hu)
        (min12_det_pos he hf' hg).le) _)
  intro hl
  obtain ⟨d,hd,hd',ht⟩ := min12_rat_left hβ (min12_surplus_cont ha hb hβ) hl
  exact min12_flag_exists ha hb hc hx hy hd (min12_signal_strict hp hx hy hd hd' hz) ht

end Selection
