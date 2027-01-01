import Run18DaggerStationary

/-! The tangency yields a global quadratic remainder, including both endpoints. -/
noncomputable section
open Real
namespace Selection

def dagger18M (z v : ℝ) := z*(1+(v-1)^2)/2-log (1+z*v)

variable {x z d v : ℝ}

theorem dagger18_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log b - log a ≤ (b-a)/a := by
  rw [←log_div hb.ne' ha.ne',sub_div,div_self ha.ne']
  exact log_le_sub_one_of_pos (div_pos hb ha)

theorem Dagger18Point.tangent (p : Dagger18Point z d) (hv : 0 ≤ v) :
    z*(v-(1+d))^2/2 ≤ dagger18M z v := by
  have hz := lt_trans (by norm_num : (0:ℝ)<2) p.high
  have h := p.lower
  have hp : 0 < 1+z*(1+d) := by positivity
  have hl := dagger18_log hp (show 0 < 1+z*v by positivity)
  have hh : log (1+z*v)-log (1+z*(1+d)) ≤ (1+z*v-(1+z*(1+d)))*d := by
    rw [show (1+z*v-(1+z*(1+d)))*d = (1+z*v-(1+z*(1+d)))/(1+z*(1+d)) by
      exact (eq_div_iff hp.ne').mpr (by rw [mul_assoc,p.critical,mul_one])]
    exact hl
  unfold dagger18M
  linarith only [hh,p.zero]

theorem dagger18_mono (hx : 2 < x) (hz : x < z) (hv : 1 ≤ v) :
    dagger18M x v < dagger18M z v := by
  have hv' := zero_lt_one.trans_le hv
  have hx' := lt_trans (by norm_num : (0:ℝ)<2) hx
  have hz' := hx'.trans hz
  have hp : 0 < 1+x*v := by positivity
  have hl := dagger18_log hp (show 0 < 1+z*v by positivity)
  have hh : (1+z*v-(1+x*v))/(1+x*v) < (z-x)/2 := by
    rw [div_lt_iff₀ hp]
    have hm : 2*v < 1+x*v := by linarith only [mul_lt_mul_of_pos_right hx hv']
    linarith only [mul_lt_mul_of_pos_left hm (sub_pos.mpr hz)]
  unfold dagger18M
  linarith only [hl,hh,mul_nonneg (sub_nonneg.mpr hz.le) (sq_nonneg (v-1))]

end Selection
