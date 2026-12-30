import Full10Ray

/-! Positive and unique normalization and absolute integrability of
the actual moments. The endpoint belongs to the closed ray. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {x C : ℝ} {S : Set ℝ}

def Full10Ray (S : Set ℝ) : Prop := S = univ ∨ ∃ a : ℝ, S = Ici a

theorem Full10Ray.up (hs : Full10Ray S) {a b : ℝ} (ha : a ∈ S) (h : a ≤ b) : b ∈ S := by
  rcases hs with rfl|⟨_,rfl⟩
  · exact mem_univ _
  exact le_trans ha h

theorem Full10Ray.int (hs : Full10Ray S) (hx : 0 ≤ x) (C : ℝ)
    {g : ℝ → ℝ} (hg : Pg9 g) : Integrable (fun t => full10Density x S C t*g t) := by
  have hm : MeasurableSet S := by
    rcases hs with rfl|⟨_,rfl⟩
    · exact MeasurableSet.univ
    exact measurableSet_Ici
  have h := cap10_int hx (p := fun _ => 1) monotone_const (fun _ => zero_le_one)
    ⟨1,by rintro _ ⟨t,rfl⟩; exact le_rfl⟩ hg
  have he : (fun t => full10Density x S C t*g t) =
      S.indicator (fun t => C*(osc9Density x (fun _ => 1) t*g t)) := by
    funext t
    by_cases ht : t ∈ S
    · simp only [full10Density,indicator_of_mem ht,osc9Density]
      ring
    simp [full10Density,indicator_of_not_mem ht]
  rw [he]
  exact (h.const_mul C).indicator hm

theorem Full10Ray.mass_pos (hs : Full10Ray S) (hx : 0 ≤ x) :
    0 < ∫ t, full10Density x S 1 t := by
  have hi : Integrable (full10Density x S 1) := by simpa using hs.int hx 1 (Pg9.cn 1)
  have hn (t : ℝ) : 0 ≤ full10Density x S 1 t := by
    unfold full10Density
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht,one_mul]
      exact (mul_pos (gaussianOmega_pos _) (gaussianPhi_pos _)).le
    simp [indicator_of_not_mem ht]
  obtain ⟨a,ha⟩ : ∃ a, a ∈ S := by
    rcases hs with rfl|⟨a,rfl⟩
    · exact ⟨0,mem_univ _⟩
    exact ⟨a,by simp⟩
  apply (integral_pos_iff_support_of_nonneg hn hi).mpr
  have he : Ioo a (a+1) ⊆ Function.support (full10Density x S 1) := by
    intro t ht
    change full10Density x S 1 t ≠ 0
    rw [full10Density,indicator_of_mem (hs.up ha ht.1.le),one_mul]
    exact (mul_pos (gaussianOmega_pos _) (gaussianPhi_pos _)).ne'
  apply lt_of_lt_of_le _ (measure_mono he)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (by linarith)

theorem full10_scale (x C : ℝ) (S : Set ℝ) (t : ℝ) :
    full10Density x S C t = C * full10Density x S 1 t := by
  by_cases ht : t ∈ S
  · simp only [full10Density,indicator_of_mem ht]
    ring
  simp [full10Density,indicator_of_not_mem ht]

theorem full10_mass (x C : ℝ) (S : Set ℝ) :
    (∫ t, full10Density x S C t) = C * (∫ t, full10Density x S 1 t) := by
  rw [← integral_mul_left]
  exact integral_congr_ae (ae_of_all _ (full10_scale x C S))

theorem Full10Ray.normalizer (hs : Full10Ray S) (hx : 0 ≤ x) :
    ∃! C : ℝ, 0 < C ∧ (∫ t, full10Density x S C t) = 1 := by
  have hz := hs.mass_pos hx
  refine ⟨_,⟨inv_pos.mpr hz,?_⟩,?_⟩
  · rw [full10_mass,inv_mul_cancel₀ hz.ne']
  intro C hC
  apply mul_right_cancel₀ hz.ne'
  rw [← full10_mass,inv_mul_cancel₀ hz.ne',hC.2]

def full10Expect (x : ℝ) (S : Set ℝ) (f : ℝ → ℝ) :=
  (∫ t, full10Density x S 1 t*f t)/(∫ t, full10Density x S 1 t)

theorem full10_expect (h : (∫ t, full10Density x S C t) = 1) (f : ℝ → ℝ) :
    full10Expect x S f = ∫ t, full10Density x S C t*f t := by
  rw [full10_mass] at h
  have hz : C = (∫ t, full10Density x S 1 t)⁻¹ := eq_inv_of_mul_eq_one_left h
  rw [full10Expect,div_eq_inv_mul,← hz,← integral_mul_left]
  apply integral_congr_ae
  filter_upwards with t
  rw [full10_scale x C S,mul_assoc]

theorem full10_209_ratio (ht : Slide10Test) (hx : 0 ≤ x) (hs : Full10Ray S)
    (h5 : full10Expect x S millsL ≤ 5) :
    let m := full10Expect x S millsL
    let Q := full10Expect x S millsQ
    let R := full10Expect x S wr9R
    0 < m ∧ R + m*Q - 2*Q^2/m < 0 := by
  obtain ⟨C,⟨hc,hm⟩,_⟩ := hs.normalizer hx
  simp only [full10_expect hm] at h5 ⊢
  exact full10_upper ht hx hs.up hc hm h5

end Selection
