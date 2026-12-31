import Triad11Combine

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {β Λ x y p q z : ℝ}

def triad11L (β Λ z : ℝ) := 1 - β*z/Λ
def triad11T (β Λ z : ℝ) := -log (triad11L β Λ z)/β

theorem triad11_LD (β Λ z : ℝ) : HasDerivAt (triad11L β Λ) (-β/Λ) z := by
  simpa [triad11L,neg_div] using ((((hasDerivAt_id' z).const_mul β).div_const Λ).const_sub 1)

theorem triad11_TD (hb : 0 < β) (hΛ : 0 < Λ) (hz : 0 < triad11L β Λ z) :
    HasDerivAt (triad11T β Λ) (1/(Λ*triad11L β Λ z)) z := by
  convert (((triad11_LD β Λ z).log hz.ne').neg.div_const β) using 1
  field_simp

theorem triad11_end_L (hΛ : 0 < Λ)
    (hl : β*x = Λ*(exp (β*p)-1)) (hr : β*y = Λ*(1-exp (-(β*q)))) :
    triad11L β Λ (-x) = exp (β*p) ∧ triad11L β Λ y = exp (-(β*q)) := by
  unfold triad11L
  rw [mul_neg,hl,hr]
  constructor <;> field_simp
  ring

theorem triad11_end_T (hb : 0 < β) (hΛ : 0 < Λ)
    (hl : β*x = Λ*(exp (β*p)-1)) (hr : β*y = Λ*(1-exp (-(β*q)))) :
    triad11T β Λ (-x) = -p ∧ triad11T β Λ 0 = 0 ∧ triad11T β Λ y = q := by
  obtain ⟨h1,h2⟩ := triad11_end_L hΛ hl hr
  unfold triad11T
  rw [h1,h2,log_exp,log_exp]
  constructor
  · field_simp
    ring
  constructor
  · simp [triad11L]
  rw [neg_neg]
  field_simp

theorem triad11_L_anti (hb : 0 < β) (hΛ : 0 < Λ) : Antitone (triad11L β Λ) :=
  fun _ _ h => sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h hb.le) hΛ.le) _

theorem triad11_range (hb : 0 < β) (hΛ : 0 < Λ)
    (hl : β*x = Λ*(exp (β*p)-1)) (hr : β*y = Λ*(1-exp (-(β*q))))
    (hz : z ∈ Icc (-x) y) :
    0 < triad11L β Λ z ∧ triad11T β Λ z ∈ Icc (-p) q := by
  obtain ⟨h1,h2⟩ := triad11_end_L hΛ hl hr
  have hr' := triad11_L_anti hb hΛ hz.2
  have hl' := triad11_L_anti hb hΛ hz.1
  rw [h2] at hr'
  rw [h1] at hl'
  have h0 := (exp_pos _).trans_le hr'
  refine ⟨h0,?_⟩
  have hL := log_le_log h0 hl'
  have hR := log_le_log (exp_pos _) hr'
  rw [log_exp] at hL hR
  unfold triad11T
  exact ⟨(le_div_iff₀ hb).mpr (by linarith only [hL]),
    (div_le_iff₀ hb).mpr (by linarith only [hR])⟩

section Scalar
variable {β Λ z S : ℝ} {L M C : ℝ → ℝ} {v : ℝ}

def triad11J (Λ S : ℝ) (L M : ℝ → ℝ) (z : ℝ) := S/(L z*M z)-Λ*S

def triad11K (β Λ S : ℝ) (L M C : ℝ → ℝ) (z : ℝ) :=
  S/(Λ*(L z)^2)*(β/M z-C z/(M z)^3)

def triad11P (β m c v : ℝ) :=
  (2*β^2*m^4-3*β*m^2*c+3*c^2-m*v)/m^5

theorem triad11_derivJ (S : ℝ) (hΛ : 0 < Λ) (hl : 0 < L z) (hm : 0 < M z)
    (hl' : HasDerivAt L (-β/Λ) z)
    (hm' : HasDerivAt M (C z/(Λ*L z*M z)) z) :
    HasDerivAt (triad11J Λ S L M) (triad11K β Λ S L M C z) z := by
  convert (((hasDerivAt_const z S).div (hl'.mul hm') (mul_pos hl hm).ne').sub_const
    (Λ*S)) using 1
  unfold triad11K
  field_simp
  ring

set_option maxHeartbeats 750000 in
theorem triad11_derivK (S : ℝ) (hΛ : 0 < Λ) (hl : 0 < L z) (hm : 0 < M z)
    (hl' : HasDerivAt L (-β/Λ) z)
    (hm' : HasDerivAt M (C z/(Λ*L z*M z)) z)
    (hc' : HasDerivAt C (v/(Λ*L z*M z)) z) :
    HasDerivAt (triad11K β Λ S L M C)
      (S/(Λ^2*(L z)^3)*triad11P β (M z) (C z) v) z := by
  have h1 := (hasDerivAt_const z S).div ((hl'.pow 2).const_mul Λ)
    (mul_pos hΛ (pow_pos hl 2)).ne'
  have h2 := ((hasDerivAt_const z β).div hm' hm.ne').sub
    (hc'.div (hm'.pow 3) (pow_pos hm 3).ne')
  convert h1.mul h2 using 1
  unfold triad11P
  field_simp
  ring

end Scalar

end Selection
