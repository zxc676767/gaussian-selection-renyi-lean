import EndpointBounds
import Mathlib.Analysis.Calculus.MeanValue

/-! Theorem 180, the analytic estimates used for a regular final point.
The two exponential remainders are proved by two differentiations,
without truncating any series or assuming bounds on remainders. -/
noncomputable section
open Real Set
namespace Profiles

def chordR (z : ℝ) : ℝ := (z - 1 + exp (-z)) / (1 - (1 + z) * exp (-z))
def chordF (β u : ℝ) : ℝ := exp ((1 - β) * u) * chordR (β * u)
def chordSlope (β : ℝ) : ℝ := 1 - 2 * β / 3
def chordS (β q : ℝ) : ℝ := (1 - exp (-(β * q))) / β

theorem chordNonneg {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hf : ∀ t, 0 ≤ t → ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro t ht
      obtain ⟨_, hd, _⟩ := hf t ht
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_, hd, _⟩ := hf t (interior_subset ht)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_, hd, hn⟩ := hf t (interior_subset ht)
      rw [hd.deriv]
      exact hn
  exact h0.symm.trans_le (hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx)

theorem chordSecondNonneg {f g : ℝ → ℝ} (h0 : f 0 = 0) (h1 : g 0 = 0)
    (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, 0 ≤ t → ∃ d : ℝ, HasDerivAt g d t ∧ 0 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x :=
  chordNonneg h0 (fun t ht => ⟨g t, hf t, chordNonneg h1 hg ht⟩) hx


theorem chordRemA {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ (2*z - 6) * exp z + 6 + 4*z + z^2 := by
  refine chordSecondNonneg (f := fun t => (2*t - 6) * exp t + 6 + 4*t + t^2)
    (g := fun t => (2*t - 4) * exp t + 4 + 2*t) (by norm_num) (by norm_num) ?_ ?_ hz
  · intro t
    have h := hasDerivAt_id' t
    convert ((((((h.const_mul 2).sub_const 6).mul (hasDerivAt_exp t)).add_const 6).add
      (h.const_mul 4)).add (h.pow 2)) using 1
    ring
  · intro t _
    refine ⟨(2*t - 2)*exp t + 2, ?_, ?_⟩
    · have h := hasDerivAt_id' t
      convert ((((h.const_mul 2).sub_const 4).mul (hasDerivAt_exp t)).add_const 4).add
        (h.const_mul 2) using 1
      ring
    · have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
      rw [← exp_add, neg_add_cancel, exp_zero] at h
      linarith

theorem chordRemB {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ (z^2 - 4*z + 6) * exp z - 6 - 2*z := by
  refine chordSecondNonneg (f := fun t => (t^2 - 4*t + 6) * exp t - 6 - 2*t)
    (g := fun t => (t^2 - 2*t + 2) * exp t - 2) (by norm_num) (by norm_num) ?_ ?_ hz
  · intro t
    have h := hasDerivAt_id' t
    convert (((((h.pow 2).sub (h.const_mul 4)).add_const 6).mul
      (hasDerivAt_exp t)).sub_const 6).sub (h.const_mul 2) using 1
    ring
  · intro t _
    refine ⟨t^2*exp t, ?_, by positivity⟩
    have h := hasDerivAt_id' t
    convert ((((h.pow 2).sub (h.const_mul 2)).add_const 2).mul
      (hasDerivAt_exp t)).sub_const 2 using 1
    ring


theorem chordR_num_pos {z : ℝ} (hz : 0 < z) : 0 < z - 1 + exp (-z) := by
  linarith [add_one_lt_exp (neg_ne_zero.mpr hz.ne')]

theorem chordR_den_pos {z : ℝ} (hz : 0 < z) : 0 < 1 - (1 + z) * exp (-z) := by
  rw [sub_pos, exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos z)]
  linarith [add_one_lt_exp hz.ne']

theorem chordR_pos {z : ℝ} (hz : 0 < z) : 0 < chordR z :=
  div_pos (chordR_num_pos hz) (chordR_den_pos hz)

theorem chordR_lower {z : ℝ} (hz : 0 < z) : 1 + z/3 ≤ chordR z := by
  rw [chordR, le_div_iff₀ (chordR_den_pos hz)]
  apply le_of_mul_le_mul_right _ (exp_pos z)
  rw [mul_assoc, sub_mul, mul_assoc, add_mul (z - 1), ← exp_add, neg_add_cancel, exp_zero]
  linarith [chordRemA hz.le]

theorem chordR_inv_lower {z : ℝ} (hz : 0 < z) : 1 - z/3 ≤ 1 / chordR z := by
  rw [chordR, one_div_div, le_div_iff₀ (chordR_num_pos hz)]
  apply le_of_mul_le_mul_right _ (exp_pos z)
  rw [mul_assoc, add_mul (z - 1), sub_mul 1 ((1 + z)*_), mul_assoc (1 + z), ← exp_add,
    neg_add_cancel, exp_zero]
  linarith [chordRemB hz.le]


theorem chordF_pos {β u : ℝ} (hb : 0 < β) (hu : 0 < u) : 0 < chordF β u :=
  mul_pos (exp_pos _) (chordR_pos (mul_pos hb hu))

/-- This analytic part of the argument remains valid up through β = 1. -/
theorem chordF_inv_lower {β p : ℝ} (hb : 0 < β) (hb' : β ≤ 1) (hp : 0 < p) :
    1 - chordSlope β * p ≤ 1 / chordF β p := by
  have ha : 0 ≤ (1 - β) * p := mul_nonneg (sub_nonneg.mpr hb') hp.le
  by_cases h : 0 ≤ 1 - β * p / 3
  · calc
      _ ≤ (1 - (1 - β) * p) * (1 - β * p / 3) := by
        unfold chordSlope
        linarith [mul_nonneg ha (mul_pos hb hp).le]
      _ ≤ exp (-((1 - β) * p)) * (1 - β * p / 3) :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-((1-β)*p))]) h
      _ ≤ exp (-((1 - β) * p)) * (1 / chordR (β * p)) :=
        mul_le_mul_of_nonneg_left (chordR_inv_lower (mul_pos hb hp)) (exp_pos _).le
      _ = 1 / chordF β p := by rw [exp_neg, ← one_div, one_div_mul_one_div, chordF]
  exact le_trans (by unfold chordSlope; linarith) (one_div_pos.mpr (chordF_pos hb hp)).le

theorem chordF_lower {β q : ℝ} (hb : 0 < β) (hb' : β ≤ 1) (hq : 0 < q) :
    1 + chordSlope β * q + ((chordSlope β)^2/2 - β^2/18) * q^2 ≤ chordF β q := by
  have ha : 0 ≤ (1 - β) * q := mul_nonneg (sub_nonneg.mpr hb') hq.le
  have hz := mul_pos hb hq
  calc
    _ ≤ (1 + (1 - β)*q + ((1 - β)*q)^2/2) * (1 + β*q/3) := by
      unfold chordSlope
      linarith [mul_nonneg (sq_nonneg ((1-β)*q)) hz.le]
    _ ≤ _ := mul_le_mul (quadratic_le_exp_of_nonneg ha) (chordR_lower hz)
      (by positivity) (exp_pos _).le


theorem chordLogRemainder {z : ℝ} (hz : 0 ≤ z) :
    1 - exp (-z) + (1 - exp (-z))^2/2 ≤ z := by
  apply sub_nonneg.mp
  refine chordNonneg (f := fun t => t - (1 - exp (-t) + (1 - exp (-t))^2/2))
    (by norm_num) ?_ hz
  intro t _
  refine ⟨(1 - exp (-t))^2, ?_, sq_nonneg _⟩
  have h := hasDerivAt_id' t
  have d := h.neg.exp.const_sub 1
  convert h.sub (d.add ((d.pow 2).div_const 2)) using 1
  ring

theorem chordS_bound {β q : ℝ} (hb : 0 < β) (hq : 0 < q) :
    chordS β q + β * chordS β q ^ 2 / 2 ≤ q := by
  have h := chordLogRemainder (mul_pos hb hq).le
  apply le_of_mul_le_mul_left _ hb
  rw [show β * (chordS β q + β * chordS β q ^ 2 / 2) =
    1 - exp (-(β*q)) + (1 - exp (-(β*q)))^2 / 2 by
      unfold chordS
      field_simp
      ring]
  exact h

theorem chordS_strict {β p q r : ℝ} (hb : 0 < β) (hp : 0 < p) (hr : 0 < r)
    (hs : 1 - exp (-(β*q)) = r * (exp (β*p) - 1)) : r * p < chordS β q := by
  rw [chordS, hs, lt_div_iff₀ hb]
  have h : β * p < exp (β*p) - 1 := by
    linarith [add_one_lt_exp (mul_pos hb hp).ne']
  linarith [mul_lt_mul_of_pos_left h hr]

theorem chordF_quadratic {β q : ℝ} (hb : 0 < β) (hb' : β ≤ 1) (hq : 0 < q) :
    1 + chordSlope β * chordS β q + (chordSlope β)^2 * chordS β q ^2 / 2 ≤ chordF β q := by
  have h1 := chordS_bound hb hq
  have h2 : 0 ≤ chordS β q :=
    div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hb hq).le))) hb.le
  have h3 : chordS β q ≤ q := by
    linarith [mul_nonneg hb.le (sq_nonneg (chordS β q))]
  have h4 : β / 3 ≤ chordSlope β := by unfold chordSlope; linarith
  have h5 : 0 ≤ chordSlope β := by linarith
  have h6 : 0 ≤ (chordSlope β)^2/2 - β^2/18 := by
    linarith [pow_le_pow_left₀ (show 0 ≤ β / 3 by positivity) h4 2]
  apply le_trans _ (chordF_lower hb hb' hq)
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h3 2) h6,
    mul_le_mul_of_nonneg_left h1 h5,
    mul_nonneg (show 0 ≤ chordSlope β * β / 2 - β^2/18 by
      linarith [mul_le_mul_of_nonneg_right h4 hb.le, sq_nonneg β]) (sq_nonneg (chordS β q))]


/-- Inequality (chord257) with the full positive square on its right side. -/
theorem chord257 {β p q r : ℝ} (hb : 0 < β) (hb' : β ≤ 1)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : 1 - exp (-(β*q)) = r * (exp (β*p) - 1)) :
    (1+r)^2/2 + (1 - r + chordSlope β * r * p)^2/2 <
      chordF β q + r^2 / chordF β p := by
  have h := chordS_strict hb hp hr hs
  have hn := mul_pos hr hp
  have hc : 0 < chordSlope β := by unfold chordSlope; linarith
  rw [← chordIdentity, show r^2 / chordF β p = r^2 * (1 / chordF β p) from
    (mul_one_div _ _).symm]
  apply add_lt_add_of_lt_of_le _ (mul_le_mul_of_nonneg_left (chordF_inv_lower hb hb' hp)
    (sq_nonneg r))
  apply lt_of_lt_of_le _ (chordF_quadratic hb hb' hq)
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le h.le 2) (sq_nonneg (chordSlope β)),
    mul_lt_mul_of_pos_left h hc]

theorem chord257_exclusion {β p q r d m : ℝ} (hb : 0 < β) (hb' : β ≤ 1)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : 1 - exp (-(β*q)) = r * (exp (β*p) - 1)) (hd : 0 < d) (hm : 2 ≤ m) :
    (1+r)^2*d/m < d * chordF β q + r^2 * (d * (1 / chordF β p)) := by
  apply impossibleChord r d m _ _ hd hm
  rw [mul_one_div]
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (chord257 hb hb' hp hq hr hs)

end Profiles
