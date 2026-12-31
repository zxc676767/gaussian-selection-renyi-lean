import Orbit11Convex

/-! A uniform second-order upper estimate for the Rényi power of the two large masses. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b c x y α β : ℝ}

theorem anchor11_small_power (hβ : 0 < β) (hu : β ≤ 1)
    (hb : 0 < b) (hx : b ≤ x) (hy : x ≤ y) :
    y^β - x^β ≤ β*b^(β-1)*(y-x) := by
  rcases hy.eq_or_lt with h|h
  · simp [h]
  have hd (t) (ht : t ∈ Icc x y) : HasDerivAt (fun s => s^β) (β*t^(β-1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl (hb.trans_le (hx.trans ht.1)).ne')
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun s => s^β) (fun s => β*s^(β-1)) h
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  rw [←(eq_div_iff (sub_pos.mpr h).ne').mp he]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hb (hx.trans ht.1.le)
    (sub_nonpos.mpr hu)) hβ.le) (sub_pos.mpr h).le

theorem anchor11_jensen (ha : 1 < α) (hu : α ≤ 2) (hb : 0 < b) (hx : b ≤ a) :
    a^α + b^α - 2*((a+b)/2)^α ≤ α*(α-1)*b^(α-1-1)*(a-b)^2/4 := by
  let m := (a+b)/2
  let K := α*(α-1)*b^(α-1-1)
  let f : ℝ → ℝ := fun t => (m+t)^α + (m-t)^α - K*t^2
  have hd (t : ℝ) : HasDerivAt f
      (α*((m+t)^(α-1)-(m-t)^(α-1)) - K*2*t) t := by
    have h := hasDerivAt_id' t
    convert ((((h.const_add m).rpow_const (Or.inr ha.le)).add
      ((h.const_sub m).rpow_const (Or.inr ha.le))).sub ((h.pow 2).const_mul K)) using 1
    ring
  have hm : AntitoneOn f (Icc 0 ((a-b)/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    have hh : t ∈ Icc 0 ((a-b)/2) := interior_subset ht
    have h1 := anchor11_small_power (sub_pos.mpr ha) (by linarith only [hu]) hb
      (show b ≤ m-t by unfold m;linarith only [hh.2]) (show m-t ≤ m+t by linarith only [hh.1])
    rw [(hd t).deriv]
    unfold K
    linarith only [mul_le_mul_of_nonneg_left h1 (zero_lt_one.trans ha).le]
  have hh : 0 ≤ (a-b)/2 := by linarith only [hx]
  have ht := hm ⟨le_rfl,hh⟩ ⟨hh,le_rfl⟩ hh
  dsimp [f,K] at ht
  rw [show m+(a-b)/2 = a by unfold m;ring, show m-(a-b)/2 = b by unfold m;ring,
    add_zero,sub_zero] at ht
  unfold m at ht
  linarith only [ht]

theorem anchor11_half (ha : 1 < α) (hb : 0 < b) (hc : 0 < c)
    (hx : b ≤ a) (hs : a+b+c = 1) :
    α*b^(α-1)*c ≤ 2*(1/2:ℝ)^α - 2*((a+b)/2)^α := by
  have h1 := orbit11_above ha hb.le
    (show b ≤ (a+b)/2 by linarith only [hx])
    (show (a+b)/2 < 1/2 by linarith only [hs,hc])
  rw [show 1/2-(a+b)/2=c/2 by linarith only [hs]] at h1
  linarith only [h1]

end Selection
