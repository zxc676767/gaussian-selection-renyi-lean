import Triad12Pade

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

set_option maxHeartbeats 1300000
variable {x y p q β Λ S C : ℝ}

def triad12T (q : ℝ) := 0.165-0.00242*q
def triad12G (z : ℝ) := 1+z/2+z^2/6+z^3/24

theorem triad12_g_lower {z : ℝ} (hz : 0 ≤ z) : z*triad12G z ≤ exp z-1 := by
  have he := sum_le_exp_of_nonneg hz 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  unfold triad12G
  linarith only [he]

theorem triad12_g_mono (hx : 0 ≤ x) (hy : x ≤ y) : triad12G x ≤ triad12G y := by
  unfold triad12G
  linarith only [hy,pow_le_pow_left₀ hx hy 2,pow_le_pow_left₀ hx hy 3]

theorem triad12_g_sign (hq : 0 ≤ q) (hu : q ≤ 6) :
    triad12D q ≤ triad12G (q*triad12T q)*(1-0.02*q) := by
  apply sub_nonneg.mp
  have hp := sub_nonneg.mpr hu
  rw [show triad12G (q*triad12T q)*(1-0.02*q) - triad12D q =
      (6-q)*(901/14400000*q^2+144263/17280000000*q^3+16459/12960000000000*q^4+
        86588401/1944000000000000*q^5+10093022789/1458000000000000000*q^6)+
        31594507381/4556250000000000000*q^7 by unfold triad12G triad12T triad12D; ring]
  positivity

theorem triad12_t_small (hp : p < 2) (hq : 0 < q) (h4 : q ≤ 4) (hK : p+q < 4.5) :
    1.275*triad12D q*triad12T q ≤ 0.27*(1-p/16) := by
  have h : 0 ≤ 83/400000-407/6400000*q+121/38400000*q^2 := by
    linarith only [sq_nonneg (q-4),h4]
  have hd : triad12D q*triad12T q ≤ 0.165+0.0081*q := by
    unfold triad12D triad12T
    linarith only [mul_nonneg hq.le h]
  linarith only [hp,hK,hd]

theorem triad12_t_large (hp : p < 0.6) (hq : 0 < q) (h6 : q ≤ 6) :
    1.18*triad12D q*triad12T q ≤ 0.27*(1-p/16) := by
  have h : 0 ≤ 123/400000-407/6400000*q+121/38400000*q^2 := by
    linarith only [sq_nonneg (q-6),h6]
  have hd : triad12D q*triad12T q ≤ 0.165+0.0082*q := by
    unfold triad12D triad12T
    linarith only [mul_nonneg hq.le h]
  linarith only [hp,h6,hd]

theorem triad12_t_force (hq : 0 < q) (h6 : q ≤ 6) (hp : p < 2) (hy : 0 < y)
    (hC : 0 < C) (hl : 1-p/16 ≤ Λ*C) (hr : Λ*q ≤ triad12D q*y)
    (ht : C*triad12D q*triad12T q ≤ 0.27*(1-p/16)) :
    q*triad12T q ≤ 0.27*y := by
  have he : (1-p/16)*q ≤ C*triad12D q*y := by
    linarith only [mul_le_mul_of_nonneg_right hl hq.le,mul_le_mul_of_nonneg_left hr hC.le]
  apply le_of_mul_le_mul_left _ (show 0 < 1-p/16 by linarith only [hp])
  linarith only [mul_le_mul_of_nonneg_right he
    (show 0 ≤ triad12T q by unfold triad12T; linarith only [h6]),
    mul_le_mul_of_nonneg_right ht hy.le]

theorem triad12_impossible (hy : 0 < y) (hq : 0 < q) (h6 : q ≤ 6)
    (hS : 0 < S) (hs : 1 < Λ*S) (hr : Λ*q ≤ triad12D q*y)
    (ht : q*triad12T q ≤ 0.27*y)
    (hw : (exp (0.27*y)-1)*S*0.04 ≤ 0.27*(exp (0.04*q)-1)) : False := by
  have hq' : 0 ≤ q*triad12T q :=
    mul_nonneg hq.le (by unfold triad12T; linarith only [h6])
  have hn : 0 ≤ 1-0.02*q := by linarith only [h6]
  have hf := (triad12_g_sign hq.le h6).trans
    (mul_le_mul_of_nonneg_right (triad12_g_mono hq' ht) hn)
  have he := mul_le_mul_of_nonneg_right (triad12_g_lower (show 0 ≤ 0.27*y by positivity)) hn
  have hg : 0.27*y*triad12D q ≤ (exp (0.27*y)-1)*(1-0.02*q) := by
    linarith only [he,mul_le_mul_of_nonneg_left hf (show 0 ≤ 0.27*y by positivity)]
  have hv := inter11_exp_upper (show 0 ≤ 0.04*q by positivity) (by linarith only [h6])
  rw [le_div_iff₀ (by linarith only [h6])] at hv
  have hk : q < S*triad12D q*y := by
    linarith only [mul_lt_mul_of_pos_right hs hq,mul_le_mul_of_nonneg_left hr hS.le]
  linarith only [hk,hv,mul_le_mul_of_nonneg_left hg hS.le,mul_le_mul_of_nonneg_right hw hn]

end Selection
