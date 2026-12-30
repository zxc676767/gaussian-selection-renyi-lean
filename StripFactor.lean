import StripSupport
import StripCauchy

/-! Joint bounds for the three complex kernels that occur in every
supporting interval, before multiplication by the common weight. -/
noncomputable section
namespace Selection

structure StripFactor (f : ℝ → ℝ) (F : ℂ → ℂ) : Prop where
  real : ∀ x : ℝ, F x = f x
  diff : ∀ z : ℂ, |z.im| ≤ 1.26 → DifferentiableAt ℂ F z
  localBound : ∀ z : ℂ, |z.im| ≤ 1.26 → |z.re| ≤ 25 → ‖F z‖ ≤ 10^4
  bound : ∀ t : ℝ, ∀ w : ℂ, stripWideBox w →
    ‖F (t-w)‖ ≤ 16500 * (gaussianOmega (t-4) * (1+(millsL (t-4))^2))

theorem strip_growth {r l : ℝ} (hr : 0 ≤ r) (h : r ≤ 5*(l+8)) :
    1 ≤ 3300*(1+l^2) ∧ r ≤ 3300*(1+l^2) ∧ r^2+26 ≤ 3300*(1+l^2) := by
  have hsq := pow_le_pow_left₀ hr h 2
  have hb : r^2+26 ≤ 3300*(1+l^2) := by nlinarith [sq_nonneg (l-8)]
  exact ⟨by nlinarith,by nlinarith [sq_nonneg (r-1)],hb⟩

theorem strip_shift {t : ℝ} {w : ℂ} (hw : stripWideBox w) :
    |((t:ℂ)-w).im| ≤ 1.26 ∧
    ‖stripOmega (t-w)‖ ≤ 5*gaussianOmega (t-4) ∧
    ‖stripL (t-w)‖ ≤ 5*(millsL (t-4)+8) := by
  have hh : |((t:ℂ)-w).im| ≤ 1.26 := by simpa using hw.2
  obtain ⟨ho,hl⟩ := strip_ratio_bound hh
  have he : t-4 ≤ ((t:ℂ)-w).re := by
    rw [Complex.sub_re,Complex.ofReal_re]
    linarith only [(abs_le.mp hw.1).2]
  have h1 := gaussianOmega_strictAnti.antitone he
  refine ⟨hh,ho.trans (by linarith only [h1]),hl.trans ?_⟩
  unfold millsL
  rw [Complex.sub_re,Complex.ofReal_re] at h1 ⊢
  linarith only [h1,(abs_le.mp hw.1).1]

theorem strip_from_growth {x : ℂ} {v l : ℝ} {y : ℂ}
    (hx : ‖x‖ ≤ 5*v) (hy : ‖y‖ ≤ 3300*(1+l^2)) :
    ‖x*y‖ ≤ 16500*(v*(1+l^2)) := by
  rw [norm_mul]
  exact (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)).trans_eq (by ring)

theorem strip_f_factor : StripFactor gaussianOmega stripOmega := by
  refine ⟨strip_omega_real,fun _ h => (strip_ratio_diff h).1,
    fun _ h hx => (strip_raw_bound h hx).1,?_⟩
  intro t w hw
  obtain ⟨_,h1,h2⟩ := strip_shift (t := t) hw
  simpa only [mul_one] using strip_from_growth (l := millsL (t-4)) (y := 1) h1
    (by rw [norm_one]; exact (strip_growth (norm_nonneg _) h2).1)

theorem strip_m_factor : StripFactor (fun t => gaussianOmega t * millsL t)
    (fun z => stripOmega z * stripL z) := by
  refine ⟨fun x => by rw [strip_omega_real,strip_L_real,Complex.ofReal_mul],
    fun _ h => (strip_ratio_diff h).1.mul (strip_ratio_diff h).2.1,
    fun _ h hx => (strip_raw_bound h hx).2.1,?_⟩
  intro t w hw
  obtain ⟨_,h1,h2⟩ := strip_shift (t := t) hw
  exact strip_from_growth h1 (strip_growth (norm_nonneg _) h2).2.1

theorem strip_q_factor : StripFactor (fun t => gaussianOmega t * millsQ t)
    (fun z => stripOmega z * stripQ z) := by
  refine ⟨fun x => by rw [strip_omega_real,strip_Q_real,Complex.ofReal_mul],
    fun _ h => (strip_ratio_diff h).1.mul (strip_ratio_diff h).2.2,
    fun _ h hx => (strip_raw_bound h hx).2.2,?_⟩
  intro t w hw
  obtain ⟨h,h1,h2⟩ := strip_shift (t := t) hw
  exact strip_from_growth h1 ((strip_Q_bound h).trans (strip_growth (norm_nonneg _) h2).2.2)

end Selection
