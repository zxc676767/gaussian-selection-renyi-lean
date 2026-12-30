import Mathlib.Tactic.LinearCombination
import RingContour

/-! Finite geometric expansions on both boundary circles. -/
noncomputable section
open Complex Set Metric
namespace Selection
variable {R A r : ℝ} {F G : ℂ → ℂ} {w : ℂ}

theorem ring_pot_step (hr : 0 < r) (h : r ≠ 1) (hw : ‖w‖ = 1)
    (hf : ContinuousOn F (sphere 0 r)) (hg : ContinuousOn G (sphere 0 r))
    (he : ∀ z ∈ sphere (0:ℂ) r, F z = z*G z) :
    ringPot r F w - w*ringPot r G w = ringMean r G := by
  have hc := ring_inv_cont hw h
  have he' : EqOn (fun z => (z-w)⁻¹*F z - w*((z-w)⁻¹*G z)) G (sphere 0 r) := by
    intro z hz
    have hne : z ≠ w := fun e => h ((ring_sphere_norm hz).symm.trans ((congrArg norm e).trans hw))
    dsimp only
    rw [he z hz]
    field_simp [sub_ne_zero.mpr hne]
    ring
  have ha := circleIntegral.integral_congr hr.le he'
  rw [circleIntegral.integral_sub ((hc.mul hf).circleIntegrable hr.le)
    ((continuousOn_const.mul (hc.mul hg)).circleIntegrable hr.le),
    circleIntegral.integral_const_mul] at ha
  unfold ringPot ringMean
  rw [← ha]
  ring

def ringOut (F : ℂ → ℂ) (n : ℕ) (z : ℂ) := F z / z^n
def ringIn (F : ℂ → ℂ) (n : ℕ) (z : ℂ) := z^n * F z

theorem RingAnalytic.out_step (hf : RingAnalytic R A F) (hw : ‖w‖ = 1) (n : ℕ) :
    ringPot R (ringOut F n) w - w*ringPot R (ringOut F (n+1)) w =
      ringMean R (ringOut F (n+1)) := by
  have hr := zero_lt_one.trans hf.gt
  have hn (z : ℂ) (hz : z ∈ sphere (0:ℂ) R) : z ≠ 0 := norm_pos_iff.mp ((ring_sphere_norm hz).symm ▸ hr)
  have hd (k : ℕ) : ContinuousOn (ringOut F k) (sphere 0 R) :=
    (hf.boundary (Or.inl rfl)).div (continuousOn_id.pow k) fun z hz => pow_ne_zero k (hn z hz)
  apply ring_pot_step hr hf.gt.ne' hw (hd n) (hd (n+1))
  intro z hz
  unfold ringOut
  rw [pow_succ]
  field_simp [hn z hz]
  ring

theorem RingAnalytic.in_step (hf : RingAnalytic R A F) (hw : ‖w‖ = 1) (n : ℕ) :
    ringPot R⁻¹ (ringIn F (n+1)) w - w*ringPot R⁻¹ (ringIn F n) w =
      ringMean R⁻¹ (ringIn F n) := by
  have hd (k : ℕ) : ContinuousOn (ringIn F k) (sphere 0 R⁻¹) :=
    (continuousOn_id.pow k).mul (hf.boundary (Or.inr rfl))
  apply ring_pot_step (inv_pos.mpr (zero_lt_one.trans hf.gt))
    (ring_inv_lt hf.gt).ne hw (hd (n+1)) (hd n)
  intro z _
  unfold ringIn
  rw [pow_succ]
  ring

def ringPlus (R : ℝ) (F : ℂ → ℂ) (k : ℕ) := ringMean R (ringOut F (k+1))

def ringMinus (R : ℝ) (F : ℂ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => ringMean R⁻¹ (ringIn F n)

def ringPoly (R : ℝ) (F : ℂ → ℂ) (n : ℕ) (w : ℂ) :=
  ∑ k ∈ Finset.range (n+1), (w^k*ringPlus R F k + w⁻¹^k*ringMinus R F k)

theorem RingAnalytic.expansion (hf : RingAnalytic R A F) (hw : ‖w‖ = 1) (n : ℕ) :
    F w - ringPoly R F n w =
      w^(n+1)*ringPot R (ringOut F (n+1)) w - w⁻¹^n*ringPot R⁻¹ (ringIn F n) w := by
  have hn : w ≠ 0 := norm_pos_iff.mp (by rw [hw];norm_num)
  induction n with
  | zero =>
    have he := hf.out_step hw 0
    have ho : ringOut F 0 = F := by ext; simp [ringOut]
    have hi : ringIn F 0 = F := by ext; simp [ringIn]
    rw [ho] at he
    simp only [ringPoly,Finset.range_one,Finset.sum_singleton,pow_zero,one_mul,ringMinus,
      add_zero,zero_add,pow_one,ringPlus,hi]
    rw [← he,← hf.formula hw]
    ring
  | succ n ih =>
    have hp := hf.out_step hw (n+1)
    have hm := hf.in_step hw n
    unfold ringPoly at ih ⊢
    rw [Finset.sum_range_succ,← sub_sub,ih,ringPlus,ringMinus,← hp,← hm,pow_succ _ (n+1)]
    have he : w⁻¹^(n+1)*w = w⁻¹^n := by rw [pow_succ,mul_assoc,inv_mul_cancel₀ hn,mul_one]
    linear_combination (ringPot R⁻¹ (ringIn F n) w) * he

end Selection
