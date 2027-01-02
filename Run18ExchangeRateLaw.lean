import Run18ExchangeRateMass
import Run18ExchangeRateRate

/-! Finite change of tail mass between two equal-entropy two-level laws. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q : Fin n → ℝ} {a b c d s r t u z w : ℝ}

theorem exchangerate18_law (hm : 0 < m) (hl : m < l) (ha : 1 < a)
    (hp : Law p) (hq : Law q) (he : entropy a p = entropy a q)
    (H : TwoMass p 1 m c s) (K : TwoMass q 1 l d t) :
    (1-c)*log ((l:ℝ)/m) ≤ exchangerate18C a (log (d/t))*((1-c)-(1-d)) ∧ c < d := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hl' : (m:ℝ) < l := by exact_mod_cast hl
  have hr := (mul_pos hm' H.1).trans_eq (H.exchangerate18_total hp).symm
  have hu := (mul_pos (hm'.trans hl') K.1).trans_eq (K.exchangerate18_total hq).symm
  have hz := exchangerate18_logs hm (hm.trans hl) H.1 K.1
    (H.exchangerate18_total hp) (K.exchangerate18_total hq)
  have hb := ((entropy_fiber_eq_power hp ha _).mp he).trans
    ((entropy_fiber_eq_power hq ha _).mp rfl).symm
  rw [H.exchangerate18_power hp ha,K.exchangerate18_power hq ha] at hb
  have ht := exchangerate18_rate ha H.px hr hu H.1 K.1 K.2.1 hz hb
  refine ⟨ht,?_⟩
  have hv := mul_pos hr (log_pos ((one_lt_div hm').mpr hl'))
  have hw := exchangerate18_pos ha (log_pos ((one_lt_div K.1).mpr K.2.1))
  linarith only [pos_of_mul_pos_right (hv.trans_le ht) hw.le]

end Selection
