import Quad10Norm

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem quad10_form_bound {r D a b c d : ℝ} (hr : 1 ≤ r) {z : ℂ}
    (hl : ‖stripL z‖ ≤ r) (hw : ‖stripOmega z‖ ≤ r)
    (ha : |a| ≤ D) (hb : |b| ≤ D) (hc : |c| ≤ D) (hd : |d| ≤ D) :
    ‖quad10Form a b c d z‖ ≤ 15*D*r^3 := by
  have hn := (abs_nonneg a).trans ha
  obtain ⟨hq,ht⟩ := quad10_norm hr hl hw
  unfold quad10Form
  apply (norm_add_le _ _).trans
  apply (add_le_add_right (norm_add_le _ _) _).trans
  apply (add_le_add_right (add_le_add_right (norm_add_le _ _) _) _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h1 := mul_le_mul hd ht (norm_nonneg _) hn
  have h2 := mul_le_mul hb hl (norm_nonneg _) hn
  have h3 := mul_le_mul hc hq (norm_nonneg _) hn
  have h4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hr (n := 3)) hn
  have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide : 1 ≤ (3:ℕ))) hn
  have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide : 2 ≤ (3:ℕ))) hn
  linarith only [ha,h1,h2,h3,h4,h5,h6]

theorem quad10_near {a b c d t r D : ℝ} (hr : 1 ≤ r) (ht : |t| ≤ r-1)
    (ha : |a| ≤ D) (hb : |b| ≤ D) (hc : |c| ≤ D) (hd : |d| ≤ D) :
    |quad10F a b c d t| ≤ 15*D*r^3 := by
  have hl : ‖stripL (t:ℂ)‖ ≤ r := by
    rw [strip_L_real,Complex.norm_real,Real.norm_of_nonneg (millsL_pos t).le]
    exact (strip_mills_bound (sub_nonneg.mpr hr) (abs_le.mp ht).2).trans_eq (sub_add_cancel _ _)
  have hw : ‖stripOmega (t:ℂ)‖ ≤ r := by
    rw [strip_omega_real,Complex.norm_real,Real.norm_of_nonneg (gaussianOmega_pos t).le]
    exact (strip_omega_bound (sub_nonneg.mpr hr) (abs_le.mp ht).1).trans_eq (sub_add_cancel _ _)
  simpa only [quad10_real,Complex.norm_real,Real.norm_eq_abs] using
    quad10_form_bound hr hl hw ha hb hc hd

def Quad10Fit (f : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, f = quad10F a b c d ∧
    |a| ≤ 10^6 ∧ |b| ≤ 10^6 ∧ |c| ≤ 10^6 ∧ |d| ≤ 10^6

theorem Quad10Fit.pg {f : ℝ → ℝ} (h : Quad10Fit f) : Pg9 f := by
  obtain ⟨a,b,c,d,rfl,_⟩ := h
  exact ((((Pg9.cn d).mul pg9_R).add (Pg9.cn a)).add
    ((Pg9.cn b).mul pg9_L)).add ((Pg9.cn c).mul pg9_Q)

end Selection
