import Tri8Bridge
import Tri8Bound
import Tri8Pair
import Mathlib.Analysis.SpecificLimits.Normed

/-! Closed polynomial surrogates of the three probabilities and both
edge slopes, with a uniform *and* a scale-dependent rigorous error. -/
noncomputable section
open Real Set Filter Topology
namespace Selection

def tri8Envelope (N : ℕ) (s : ℝ) :=
  (2+tri8Err N (s^2/3))*tri8Err N (s^2/3)

def tri8PM (N : ℕ) (a b : ℝ) :=
  1/3 + (a*tri8Primitive N a b + b*tri8Primitive N b a)

def tri8S (N : ℕ) (e : ℝ) := 2*tri8W N 0 e + tri8W N e 0

variable {N : ℕ} {a b e s : ℝ}

theorem tri8_degree (hN : 6 ≤ N) (hs : s ≤ 16/5) (hn : 0 ≤ s) :
    2*(s^2/3) ≤ (N:ℝ)+1 := by
  have hh : (6:ℝ) ≤ N := by exact_mod_cast hN
  linarith only [pow_le_pow_left₀ hn hs 2,hh]

theorem tri8_w_error (hN : 6 ≤ N) (hs : s ≤ 16/5)
    (ha : |a| ≤ s) (hz : |2*b-a| ≤ 2*s) :
    |tri8Weight a b-tri8W N a b| ≤ tri8Envelope N s := by
  obtain ⟨hx,hy⟩ := tri8_scale_gap ha hz
  have hn := tri8_degree hN hs ((abs_nonneg _).trans ha)
  unfold tri8Weight tri8W tri8Envelope
  refine tri8_bound_product ?_ (tri8_phi_factor_bound _) (tri8_exp_trunc hn hx)
    (tri8_bound_factor (hz.trans (by linarith only [hs])) (tri8_poly_error hn hy))
  rw [abs_of_pos (exp_pos _),exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

theorem tri8_w_integral_error (hN : 6 ≤ N) (hs : s ≤ 16/5)
    (ha : |a| ≤ s) (hz : |2*b-a| ≤ 2*s) :
    |(∫ t in (0:ℝ)..1, tri8Weight (a*t) (b*t))-tri8Primitive N a b| ≤ tri8Envelope N s := by
  rw [← tri8_W_primitive]
  apply tri8_integral_error (tri8_weight_cont a b) (tri8_W_cont N a b)
  intro t ht
  apply tri8_w_error hN hs
  · rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans ha
  · rw [show 2*(b*t)-a*t = (2*b-a)*t by ring,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans hz

theorem tri8_linear_error {x y u v δ : ℝ} (a b : ℝ) (hx : |x-u| ≤ δ) (hy : |y-v| ≤ δ) :
    |(a*x+b*y)-(a*u+b*v)| ≤ (|a|+|b|)*δ := by
  rw [show a*x+b*y-(a*u+b*v) = a*(x-u)+b*(y-v) by ring]
  refine (abs_add _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

theorem tri8_mass_error (hN : 6 ≤ N) (hs : s ≤ 16/5)
    (ha : |a| ≤ s) (hb : |b| ≤ s) (hab : |a-b| ≤ s) :
    |tri8Mass a b-tri8PM N a b| ≤ (|a|+|b|)*tri8Envelope N s := by
  have hza : |2*b-a| ≤ 2*s := by
    rw [show 2*b-a = b+(b-a) by ring]
    apply (abs_add _ _).trans
    rw [abs_sub_comm b a]
    linarith only [hb,hab]
  have hzb : |2*a-b| ≤ 2*s := by
    rw [show 2*a-b = a+(a-b) by ring]
    exact (abs_add _ _).trans (by linarith only [ha,hab])
  have hf : Continuous (fun t => a*tri8Weight (a*t) (b*t)) := continuous_const.mul (tri8_weight_cont a b)
  have hg : Continuous (fun t => b*tri8Weight (b*t) (a*t)) := continuous_const.mul (tri8_weight_cont b a)
  rw [tri8_mass_eval,tri8Prob,tri8PM,add_sub_add_left_eq_sub,
    intervalIntegral.integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  exact tri8_linear_error a b (tri8_w_integral_error hN hs ha hza)
    (tri8_w_integral_error hN hs hb hzb)

theorem tri8_split_error (hN : 6 ≤ N) (hs : s ≤ 16/5) (he : |e| ≤ s) :
    |tri8Split e-tri8S N e| ≤ 3*tri8Envelope N s := by
  have h0 : |(0:ℝ)| ≤ s := by rw [abs_zero]; exact (abs_nonneg _).trans he
  have hz : |2*e-0| ≤ 2*s := by
    rw [sub_zero,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith only [he]
  have hz' : |2*0-e| ≤ 2*s := by
    rw [mul_zero,zero_sub,abs_neg]
    linarith only [he,abs_nonneg e]
  have hh := tri8_linear_error 2 1 (tri8_w_error hN hs h0 hz) (tri8_w_error hN hs he hz')
  rw [tri8_split_eval,tri8S]
  norm_num at hh
  exact hh

def tri8Radius (s : ℝ) (N : ℕ) := 7*tri8Envelope N s

theorem tri8_radius_zero (s : ℝ) : Tendsto (tri8Radius s) atTop (𝓝 0) := by
  have ht := (Real.summable_pow_div_factorial (s^2/3)).tendsto_atTop_zero
  have hr : Tendsto (fun N => tri8Err N (s^2/3)) atTop (𝓝 0) := by
    simpa only [zero_mul,tri8Err] using ht.mul_const (2:ℝ)
  simpa only [mul_zero,tri8Radius,tri8Envelope] using
    (((hr.const_add 2).mul hr).const_mul 7)

theorem tri8_envelope_nonneg (N : ℕ) (s : ℝ) : 0 ≤ tri8Envelope N s := by
  unfold tri8Envelope tri8Err
  positivity

theorem tri8_mass_radius (hs : s ≤ 16/5)
    (ha : |a| ≤ s) (hb : |b| ≤ s) (hab : |a-b| ≤ s) :
    ∀ N, 6 ≤ N → |tri8Mass a b-tri8PM N a b| ≤ tri8Radius s N := by
  intro N hN
  exact (tri8_mass_error hN hs ha hb hab).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hs,ha,hb] : |a|+|b| ≤ 7) (tri8_envelope_nonneg N s))

theorem tri8_split_radius (hs : s ≤ 16/5) (he : |e| ≤ s) :
    ∀ N, 6 ≤ N → |tri8Split e-tri8S N e| ≤ tri8Radius s N := by
  intro N hN
  exact (tri8_split_error hN hs he).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 7) (tri8_envelope_nonneg N s))

end Selection

