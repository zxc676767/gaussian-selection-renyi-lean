import Run18BarrierMass

/-! Explicit error of replacing the large atom by the order-and-entropy parameter. -/
noncomputable section
open Real Set
namespace Selection

def value18R (a h : ℝ) := exp ((1-a)*h/a)

def value18D (a h : ℝ) (m : ℕ) := exp (-((a-1)*log m)) / (value18R a h)^(a-1)

variable {m : ℕ} {a h b : ℝ}

theorem value18_level (ha : 1 < a) (hh : 0 < h) :
    value18R a h ∈ Ioo (0:ℝ) 1 ∧ (value18R a h)^a = exp ((1-a)*h) := by
  have hp := zero_lt_one.trans ha
  refine ⟨⟨exp_pos _,exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr ha) hh) hp)⟩,?_⟩
  rw [value18R,Real.rpow_def_of_pos (exp_pos _),log_exp,div_mul_cancel₀ _ hp.ne']

theorem value18_moment (hm : 0 < m) (ha : 1 < a) (hb : b ∈ Ioo (0:ℝ) 1) :
    b^a ≤ twoPower 1 m a b ∧ twoPower 1 m a b ≤ b^a + exp (-((a-1)*log m)) := by
  have hx : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have ht := sub_pos.mpr hb.2
  have hs := div_pos ht hx
  have he : exp (-((a-1)*log m)) = (1/(m:ℝ)) ^ (a-1) := by
    rw [Real.rpow_def_of_pos (one_div_pos.mpr hx),one_div,log_inv,neg_mul,mul_comm]
  rw [twoPower,Nat.cast_one,div_one,one_mul,barrier18_power a hs,←mul_assoc (m:ℝ),
    mul_div_cancel₀ _ hx.ne',he]
  refine ⟨le_add_of_nonneg_right (by positivity),add_le_add_left ?_ _⟩
  refine (mul_le_of_le_one_left (Real.rpow_nonneg hs.le _) (sub_le_self _ hb.1.le)).trans ?_
  exact Real.rpow_le_rpow hs.le
    (div_le_div_of_nonneg_right (sub_le_self _ hb.1.le) hx.le) (sub_nonneg.mpr ha.le)

theorem value18_ratio (hm : 0 < m) (ha : 1 < a) (hh : 0 < h)
    (hr : TwoRoot 1 m a h b) :
    0 ≤ value18R a h - b ∧ value18R a h - b ≤ value18D a h m := by
  have hb : 0 < b := lt_trans (by positivity) hr.1.1
  obtain ⟨hs,he⟩ := value18_level ha hh
  have hv := value18_moment hm ha (b := b) ⟨hb,hr.1.2⟩
  rw [hr.2,←he] at hv
  have ht : b ≤ value18R a h := by
    by_contra! hx
    exact hv.1.not_lt (Real.rpow_lt_rpow hs.1.le hx (zero_lt_one.trans ha))
  refine ⟨sub_nonneg.mpr ht,(le_div_iff₀ (Real.rpow_pos_of_pos hs.1 _)).mpr ?_⟩
  have hu := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le ht
    (sub_nonneg.mpr ha.le)) hb.le
  rw [barrier18_power a hs.1,barrier18_power a hb] at hv
  linarith only [hv.2,hu]

end Selection
