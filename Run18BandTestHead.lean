import RenyiLaw

/-! Entropy bounds on the leading atom, with no positivity assumption on
the rest of the support. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

theorem bandtest18_max (hp : Law p) (ha : 1 < a) (he : entropy a p = h)
    (hi : 0 < p i) (hm : ∀ k, p k ≤ p i) :
    exp (-h) ≤ p i ∧ p i ≤ exp ((1-a)*h/a) := by
  have e := (entropy_fiber_eq_power hp ha h).mp he
  have h0 := zero_lt_one.trans ha
  have hu : (p i)^a ≤ exp ((1-a)*h) := by
    rw [← e]
    exact Finset.single_le_sum
      (f := fun k => (p k)^a) (fun k _ => Real.rpow_nonneg (hp.1 k) a) (Finset.mem_univ i)
  have hl : exp ((1-a)*h) ≤ (p i)^(a-1) := by
    rw [← e]
    calc
      _ ≤ ∑ k, p k*(p i)^(a-1) := by
        apply Finset.sum_le_sum
        intro k _
        rcases (hp.1 k).eq_or_lt with hz|hz
        · rw [← hz,Real.zero_rpow h0.ne',zero_mul]
        have hb := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hz.le (hm k) (sub_nonneg.mpr ha.le)) hz.le
        rwa [Real.rpow_sub_one hz.ne',mul_div_cancel₀ _ hz.ne'] at hb
      _ = _ := by rw [← Finset.sum_mul,hp.2,one_mul]
  have h1 := log_le_log (exp_pos _) hl
  have h2 := log_le_log (rpow_pos_of_pos hi _) hu
  rw [log_exp,log_rpow hi] at h1
  rw [log_exp,log_rpow hi] at h2
  constructor
  · rw [← log_le_log_iff (exp_pos _) hi,log_exp]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ha)
    linarith only [h1]
  rw [← log_le_log_iff hi (exp_pos _),log_exp,le_div_iff₀ h0]
  linarith only [h2]

end Selection
