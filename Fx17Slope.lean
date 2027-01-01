import Fx17Cdf
import Rat17Samples

noncomputable section
namespace Selection

def fx17Ratio (x : ℤ) := fx17Pdf x/fx17Phi x
def fx17Slope (x : ℤ) := fx17Pdf x * (fx17Arg x+fx17Ratio x)

theorem fx17_ratio {x : ℤ} (hx : |fx17Arg x| ≤ 14)
    (hu : 0 < fx17Calc 0 x) (hv : 0 < fx17Calc 2 x) :
    0 < fx17Phi x ∧ |fx17Ratio x| ≤ 17 := by
  have h20 : |fx17Arg x| ≤ 20 := hx.trans (by norm_num)
  have hg := rat17_cdf_lower hx
  have he := abs_le.mp (rat17_cdf h20)
  have hp := abs_le.mp (fx17_phi h20 hv)
  have hf := abs_le.mp (fx17_pdf h20 hu)
  have hs : 0 < fx17Phi x := by linarith only [hg,he,hp]
  refine ⟨hs,?_⟩
  obtain ⟨hpos,hr⟩ := rat17_ratio hx
  rw [rat17Ratio,abs_div,abs_of_pos hpos,div_le_iff₀ hpos,abs_le] at hr
  rw [fx17Ratio,abs_div,abs_of_pos hs,div_le_iff₀ hs,abs_le]
  constructor <;> linarith only [hr,hp,hf,hg,he]

theorem fx17_slope {x : ℤ} (hx : |fx17Arg x| ≤ 14)
    (hu : 0 < fx17Calc 0 x) (hv : 0 < fx17Calc 2 x) :
    |rat17D (fx17Arg x)-fx17Slope x| ≤ 1/10^70 := by
  have h20 : |fx17Arg x| ≤ 20 := hx.trans (by norm_num)
  obtain ⟨hp,hr⟩ := rat17_ratio hx
  obtain ⟨hq,hs⟩ := fx17_ratio hx hu hv
  have he : rat17Cdf (fx17Arg x) * rat17Ratio (fx17Arg x) = rat17Pdf (fx17Arg x) :=
    mul_div_cancel₀ _ hp.ne'
  have hi : fx17Phi x * fx17Ratio x = fx17Pdf x :=
    mul_div_cancel₀ _ hq.ne'
  have hl : |fx17Arg x + rat17Ratio (fx17Arg x) + fx17Ratio x| ≤ 47 :=
    (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hx hr)) hs).trans
      (by norm_num))
  have hm : |rat17Ratio (fx17Arg x)*fx17Ratio x| ≤ 16*17 := by
    rw [abs_mul]
    exact mul_le_mul hr hs (abs_nonneg _) (by norm_num)
  rw [rat17D,fx17Slope,rat17_diff _ _ _ _ _ _ _ he hi]
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_mul (rat17Ratio _ * _)]
  exact (add_le_add (mul_le_mul hl (fx17_pdf h20 hu) (abs_nonneg _) (by norm_num))
    (mul_le_mul hm (fx17_phi h20 hv) (abs_nonneg _) (by norm_num))).trans (by norm_num)

end Selection
