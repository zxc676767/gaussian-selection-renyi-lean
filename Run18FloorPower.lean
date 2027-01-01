import Run18FloorBinary

noncomputable section
open Real Set
namespace Selection

def floor18A (t : ℝ) := 1-exp (-t/2)
def floor18U (m : ℕ) (b : ℝ) := 2*b*log m
def floor18T (b h : ℝ) := 2*b*h
def floor18F (u : ℝ) := √u / floor18A u

variable {x b u t h : ℝ} {m : ℕ}

theorem floor18_a_pos (hu : 0 < u) : 0 < floor18A u :=
  sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [hu]))

theorem floor18_a_one (u : ℝ) : floor18A u < 1 := sub_lt_self _ (exp_pos _)

theorem floor18_a_mono : StrictMono floor18A := by
  intro x y h
  exact sub_lt_sub_left (exp_lt_exp.mpr (by linarith only [h] : -y/2 < -x/2)) _

theorem floor18_scale (b h : ℝ) : floor18A (2*b*h) = 1-exp (-(b*h)) := by
  rw [floor18A,show -(2*b*h)/2 = -(b*h) by ring]

theorem floor18_power (hm : 0 < m) (hb : 0 < b)
    (hx : x ∈ Ioo (0:ℝ) 1) (he : twoPower 1 m (1+b) x = exp ((1-(1+b))*h)) :
    0 ≤ floor18A (floor18T b h) - (1-x)*floor18A (floor18U m b) ∧
    floor18A (floor18T b h) - (1-x)*floor18A (floor18U m b) ≤ b*log 2 := by
  rw [floor18_expand hm hx,show (1-(1+b))*h = -(b*h) by ring] at he
  have hh : exp (-(b*log m)) ≤ 1 := exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hb.le (log_nonneg (by exact_mod_cast hm))))
  have h1 := floor18_rem hx hb
  have h2 := floor18_rem (x := 1-x) ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩ hb
  rw [floor18T,floor18U,floor18_scale,floor18_scale]
  constructor
  · linarith only [he,h1.1,mul_nonneg h2.1 (exp_pos (-(b*log m))).le]
  have hl := mul_le_of_le_one_right h2.1 hh
  have hr := mul_le_mul_of_nonneg_left (floor18_binary hx) hb.le
  unfold bin18H at hr
  linarith only [he,h1.2,h2.2,hl,hr]

end Selection
