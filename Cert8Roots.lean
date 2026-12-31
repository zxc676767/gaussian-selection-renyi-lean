import Cert8Cross
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Each thousandth-root witness is checked by integer powering.
Binary powering of enclosures keeps the integer widths bounded. -/
namespace Selection

def cert8Sq (a : Cert8Box) := cert8BoxMul a a

def cert8Quick (a : Cert8Box) (n : ℕ) : ℕ → Cert8Box
  | 0 => cert8BoxPow a n
  | d+1 =>
    let w := cert8Sq (cert8Quick a (n/2) d)
    if n%2 = 0 then w else cert8BoxMul a w

theorem Cert8In.quick {a : Cert8Box} {x : ℝ} (ha : Cert8In a x) (n d : ℕ) :
    Cert8In (cert8Quick a n d) (x^n) := by
  induction d generalizing n with
  | zero => exact ha.pow n
  | succ d ih =>
    have h := (ih (n/2)).mul (ih (n/2))
    rw [← pow_add] at h
    rw [cert8Quick]
    split
    · rw [show n/2+n/2=n by omega] at h
      exact h
    have hh := ha.mul h
    rw [← pow_succ',show n/2+n/2+1=n by omega] at hh
    exact hh

def cert8RootBox (a r : Cert8Box) : Bool :=
  0 ≤ r.1 && 0 ≤ r.2 &&
  (cert8Quick (r.1,r.1) 1000 10).2 ≤ a.1 &&
  a.2 ≤ (cert8Quick (r.2,r.2) 1000 10).1

theorem cert8_single (m : ℤ) : Cert8In (m,m) ((m:ℝ)/cert8DenX) := by
  simp [Cert8In,div_mul_cancel₀ _ cert8_denpos.ne']

theorem Cert8In.root {a r : Cert8Box} {x : ℝ} (ha : Cert8In a x)
    (hx : 0 ≤ x) (h : cert8RootBox a r = true) :
    Cert8In r (x^((1:ℝ)/1000)) := by
  simp only [cert8RootBox,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,hu⟩,h1⟩,h2⟩ := h
  have hp := cert8_denpos
  have hl' : ((r.1:ℝ)/cert8DenX)^1000 ≤ x := by
    apply le_of_mul_le_mul_right _ hp
    exact ((cert8_single r.1).quick 1000 10).2.trans ((Int.cast_le.mpr h1).trans ha.1)
  have hu' : x ≤ ((r.2:ℝ)/cert8DenX)^1000 := by
    apply le_of_mul_le_mul_right _ hp
    exact ha.2.trans ((Int.cast_le.mpr h2).trans ((cert8_single r.2).quick 1000 10).1)
  have he : (x^((1:ℝ)/1000))^1000 = x := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx]
    norm_num
  rw [← he] at hl' hu'
  exact ⟨(div_le_iff₀ hp).mp ((pow_le_pow_iff_left₀
    (div_nonneg (Int.cast_nonneg.mpr hl) hp.le) (Real.rpow_nonneg hx _) (by decide : 1000 ≠ 0)).mp hl'),
    (le_div_iff₀ hp).mp ((pow_le_pow_iff_left₀
    (Real.rpow_nonneg hx _) (div_nonneg (Int.cast_nonneg.mpr hu) hp.le) (by decide : 1000 ≠ 0)).mp hu')⟩

theorem cert8_milli {x : ℝ} {r : Cert8Box} (hx : 0 ≤ x)
    (hr : Cert8In r (x^((1:ℝ)/1000))) (m : ℕ) :
    Cert8In (cert8Quick r m 12) (x^((m:ℝ)/1000)) := by
  have h := hr.quick m 12
  rw [← Real.rpow_natCast,← Real.rpow_mul hx,show (1:ℝ)/1000*m = m/1000 by ring] at h
  exact h

end Selection
