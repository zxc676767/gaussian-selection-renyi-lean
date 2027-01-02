import Run18SpreadMass
import Run18ExchangeRateMass

/-! The log odds of the larger support are bounded in terms of
the smaller one, conditional on the necessary price bound. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q v : Fin n → ℝ} {i j k w : Fin n}
  {a h b E x z r u s t c d : ℝ}

theorem BandTest18Pair.spread18_head (H : BandTest18Pair p a h i j)
    (hp : Law p) (ha : 1 < a) (he : entropy a p = h) (hh : h < log 2)
    (hd : 0 < d) (hd' : d ≤ 1) : log d-log (p i) ≤ 1 := by
  have hx : ∀ k, p k ≤ p i := by
    intro k
    by_cases hk : k = i
    · exact le_of_eq (congrArg p hk)
    exact (H.rest k hk).trans H.lt.le
  have ht := log_le_log (exp_pos _) (bandtest18_max hp ha he (H.pos.trans H.lt) hx).1
  rw [log_exp] at ht
  linarith only [ht,hh,log_nonpos hd.le hd',log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem spread18_odds (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (hh : log d-log c ≤ 1) (hm : 0 < m) (hl : 0 < l)
    (hr : 1-c = m*s) (hu : 1-d = l*t) (hb : 1-c ≤ 2*(1-d)) :
    log (d/t) ≤ log (c/s)+log ((l:ℝ)/m)+2 := by
  have hr' := (mul_pos (Nat.cast_pos.mpr hm) hs).trans_eq hr.symm
  have hu' := (mul_pos (Nat.cast_pos.mpr hl) ht).trans_eq hu.symm
  rw [log_div hd.ne' ht.ne',log_div hc.ne' hs.ne']
  linarith only [hh,spread18_log hr' hu' hb,exchangerate18_logs hm hl hs ht hr hu]

end Selection
