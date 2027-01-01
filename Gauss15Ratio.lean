import Gauss15Norm
import Tube15Bounds

noncomputable section
namespace Selection

/-- One inequality on ordered pairs. Its strictness rules out zeros of
the probability even if both incident edge values vanish. -/
def Gauss15Ratio : Prop := ∀ a b, Gauss15Zone a b →
  ‖gauss15Edge a b‖+‖gauss15Edge b a‖ < 320*‖gauss15P a b‖

theorem Gauss15Ratio.nonzero (h : Gauss15Ratio) : Gauss15Nonzero := by
  intro a b hz he
  have ht := h _ _ hz
  rw [he,norm_zero] at ht
  linarith only [ht,norm_nonneg (gauss15Edge a b),norm_nonneg (gauss15Edge b a)]

theorem gauss15_v_bound (h : Gauss15Ratio) {a b : ℂ} (hz : Gauss15Zone a b)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/4) (hu : ‖gauss15U t a b‖ ≤ 1.3) :
    ‖gauss15V t a b‖ ≤ 215 := by
  have hp := norm_pos_iff.mpr (h.nonzero _ _ hz)
  have hs := gauss15_safe h.nonzero hz
  have hv := gauss15_v_mul t hs
  have hk : ‖gauss15K a b‖ ≤ 640*‖gauss15P a b‖ := by
    have hg : ‖gauss15G a b‖ ≤ 1 := gauss15_edge_bound (gauss15_opposite hz)
    exact (tube15_det (f := gauss15Edge b a) (gauss15_edge_bound hz) hg).trans
      (by linarith only [h a b hz])
  apply le_of_mul_le_mul_left _ hp
  calc
    ‖gauss15P a b‖*‖gauss15V t a b‖ = t*‖gauss15K a b‖*‖gauss15U t a b‖ := by
      rw [←norm_mul,hv,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    _ ≤ (1/4)*(640*‖gauss15P a b‖)*1.3 := by gcongr
    _ ≤ ‖gauss15P a b‖*215 := by linarith only [hp]

theorem gauss15_u_bound (d : Bool) {a b : ℂ}
    (hs : Gauss15Safe a b) (hp : ‖gauss15P a b‖ ≤ 2.8) :
    ‖gauss15U (node12Order d) a b‖ ≤ 1.3 := by
  obtain ⟨m,hm,ht⟩ : ∃ m : ℕ, 4 ≤ m ∧ (m:ℝ)*node12Order d = 1 := by
    cases d
    · exact ⟨4,le_rfl,by norm_num [node12Order]⟩
    exact ⟨16,by decide,by norm_num [node12Order]⟩
  have he := gauss15_root ht hs
  by_contra! hh
  have h : (1.3:ℝ)^4 ≤ ‖gauss15P a b‖ := by
    rw [←he,norm_pow]
    exact (pow_le_pow_left₀ (by norm_num) hh.le 4).trans
      (pow_le_pow_right₀ (by linarith only [hh]) hm)
  linarith only [h,hp]

end Selection