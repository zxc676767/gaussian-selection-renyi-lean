import Run18BarrierGap

noncomputable section
open Real
namespace Selection

theorem barrier18_invert {k b l c z : ℝ}
    (hk : 0 < k) (hb : 0 < b) (hl : 0 < l) (hc : 0 < c)
    (hz : z ≤ k) (hlk : 2*c ≤ l*k) (ht : l-c/k < b*(k+z)) :
    1/b < (k+z)/l + 4*c/l^2 := by
  have hh : c/k ≤ l/2 := (div_le_iff₀ hk).mpr (by linarith only [hlk])
  have hp : l < 4*b*k := by
    have hu := mul_le_mul_of_nonneg_left hz hb.le
    linarith only [ht,hu,hh]
  have hv : c/k < b*(4*c/l) := by
    rw [div_lt_iff₀ hk,←mul_div_assoc,div_mul_eq_mul_div,lt_div_iff₀ hl]
    linarith only [mul_lt_mul_of_pos_left hp hc]
  have hg : l < b*((k+z)+4*c/l) := by linarith only [ht,hv]
  rw [show (k+z)/l + 4*c/l^2 = ((k+z)+4*c/l)/l by rw [add_div (k+z) (4*c/l),div_div,pow_two]]
  rw [div_lt_div_iff₀ hb hl,one_mul,mul_comm _ b]
  exact hg

theorem barrier18_reciprocal {n : ℕ} [NeZero n] {a : ℝ}
    (hn : 2 < n) (ha : 1 < a) (hr : Barrier18Race n a)
    (hk : 1 ≤ barrier18K (n-1))
    (hlk : 2*barrier18B ≤ bin18Lambda*barrier18K (n-1)) :
    1/(a-1) < (barrier18K (n-1) + barrier18Z (barrier18K (n-1)))/bin18Lambda +
      4*barrier18B/bin18Lambda^2 :=
  barrier18_invert (barrier18_K_pos (by omega)) (sub_pos.mpr ha) bin18_lambda
    barrier18_B_pos (barrier18_z_le hk) hlk (barrier18_two_terms hn ha hr hk)

end Selection
