import Run18ExchangeRateLog
import TwoLevelBlocks

/-! Eliminate the multiplicity in the power sum by using the total
tail mass as a variable. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q : Fin n → ℝ} {a b c d s r t u z w : ℝ}

theorem TwoMass.exchangerate18_total (H : TwoMass p 1 m c s) (hp : Law p) :
    1-c = m*s := by
  have he := H.total.mp hp
  rw [Nat.cast_one,one_mul] at he
  linarith only [he]

theorem TwoMass.exchangerate18_power (H : TwoMass p 1 m c s) (hp : Law p) (ha : 1 < a) :
    ∑ i, (p i)^a = c^a+(1-c)*s^(a-1) := by
  have hn := (zero_lt_one.trans ha).ne'
  have he := H.sum (fun t => t^a) (Real.zero_rpow hn)
  rw [he,Nat.cast_one,one_mul,H.exchangerate18_total hp,mul_assoc,
    rpow_sub_one H.1.ne',mul_div_cancel₀ _ H.1.ne']

theorem exchangerate18_logs (hm : 0 < m) (hl : 0 < l)
    (hs : 0 < s) (ht : 0 < t) (hr : r = m*s) (hu : u = l*t) :
    log s-log t = log r-log u+log ((l:ℝ)/m) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hq : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  rw [hr,hu,log_mul hp.ne' hs.ne',log_mul hq.ne' ht.ne',log_div hq.ne' hp.ne']
  ring

end Selection
