import Triad12Read
import Inter11Regular
import Triad11Lower

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def triad12Rate (s : ℝ) := deriv triad12M s/(triad12M s)^2+0.04

theorem triad12_rate_deriv (s : ℝ) : HasDerivAt triad12Rate
    ((triad12M s*deriv (deriv triad12M) s-2*(deriv triad12M s)^2)/(triad12M s)^3) s := by
  have h1 : HasDerivAt triad12M (deriv triad12M s) s :=
    ((gaussianM_smooth triad12_ones 0).1 s).hasDerivAt
  have h2 : HasDerivAt (deriv triad12M) (deriv (deriv triad12M) s) s :=
    ((gaussianM_smooth triad12_ones 0).2 s).hasDerivAt
  have hp := triad12_m_pos s
  convert (h2.div (h1.pow 2) (sq_pos_of_pos hp).ne').add_const 0.04 using 1
  field_simp
  ring

theorem triad12_rate_down {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    (hu : triad12M t ≤ 5) : triad12Rate t ≤ triad12Rate s := by
  rcases ht.eq_or_lt with e|h
  · rw [e]
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope triad12Rate
    (fun z => (triad12M z*deriv (deriv triad12M) z-2*(deriv triad12M z)^2)/(triad12M z)^3)
    h (fun z _ => (triad12_rate_deriv z).continuousAt.continuousWithinAt)
      (fun z _ => triad12_rate_deriv z)
  have h1 : triad12M v ≤ 5 := ((gaussianM_increasing triad12_ones 0).monotone hv.2.le).trans hu
  obtain ⟨ε,hε,hm⟩ := low10_margin quad10_closed
  have h2 := hm triad12_ones (w := 0) (fun _ _ => le_rfl)
    ⟨0,nearUniform_pos (by decide) 0,rfl⟩ (hs.trans hv.1.le) h1
  have h3 : triad12M v*deriv (deriv triad12M) v-2*(deriv triad12M v)^2 ≤ 0 := by
    have hp := mul_pos hε (triad12_m_pos v)
    unfold triad12M at hp ⊢
    linarith only [h2,hp]
  have h4 := div_nonpos_of_nonpos_of_nonneg h3 (pow_pos (triad12_m_pos v) 3).le
  rw [he,div_le_iff₀ (sub_pos.mpr h),zero_mul] at h4
  exact sub_nonpos.mp h4

def Triad12Span (l r : ℝ) : Prop :=
  ∀ s, 0 ≤ s → triad12M s ∈ Icc l r →
    0.27*triad12M s-0.04*(triad12M s)^2 ≤ deriv triad12M s

theorem Triad12Span.join {l r m : ℝ} (hl : Triad12Span l m) (hr : Triad12Span m r) :
    Triad12Span l r := by
  intro s hs hu
  rcases le_total (triad12M s) m with h|h
  · exact hl s hs ⟨hu.1,h⟩
  exact hr s hs ⟨h,hu.2⟩

theorem Triad12Hit.span {l r : ℝ} (h : Triad12Hit l r) (hl : 0 < l) : Triad12Span l r := by
  intro s hs hu
  obtain ⟨t,_,ht,hb,he⟩ := h
  have hst : s ≤ t := (gaussianM_increasing triad12_ones 0).le_iff_le.mp (hu.2.trans ht)
  have h1 := triad12_rate_down hs hst hb
  change 0.27 ≤ l*triad12Rate t at he
  have h2 : 0 < triad12Rate t :=
    pos_of_mul_pos_right ((by norm_num : (0:ℝ)<0.27).trans_le he) hl.le
  have h3 := he.trans (mul_le_mul hu.1 h1 h2.le (triad12_m_pos s).le)
  have h4 := mul_le_mul_of_nonneg_right h3 (triad12_m_pos s).le
  unfold triad12Rate at h4
  rw [mul_right_comm (triad12M s),← sq,mul_comm ((triad12M s)^2),add_mul,
    div_mul_cancel₀ _ (sq_pos_of_pos (triad12_m_pos s)).ne'] at h4
  linarith only [h4]

end Selection
