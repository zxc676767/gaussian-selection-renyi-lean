import Run18PolyFloor
import Run18PolyScale

/-! The complete comparison includes the two degenerate gaps. -/
noncomputable section
open Real SharpGap
namespace Selection

variable {b U S V d e : ℝ}

theorem poly18_bound (hd : 0 ≤ d) (he : 0 ≤ e) (hde : 0 < d+e)
    (hs : 0 < S) (hb : 0 < b) (hm : b ≤ 0.23) (hf : peak18Floor ≤ U)
    (hu : S ≤ U+d/2) (hq : d/4 ≤ U) (hv : V ≤ S+e/2)
    (hl : rise d (b*U) ≤ fall e (b*V)) : S+e < poly18Radius b := by
  let w := √(1/(2*b))
  have hw : 0 < w := by unfold w; positivity
  have hw' : 2*b*w^2 = 1 := by
    unfold w
    rw [sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  rcases le_total U w with h|h
  · have hp := peak18_floor_pos.trans_le hf
    have ht : S ≤ 3*U := by linarith only [hu,hq]
    have hh := poly18_displacement hd he (mul_pos hb hp) hl hu ht
      (show U ≤ 3*U by linarith only [hp])
    rw [show b*U*(3*U-U)^2/3 = 4*b*U^3/3 by ring] at hh
    exact hh.trans_le (poly18_low hb hm hw hw' hf h)
  have hh := sharp18_middle hd he hde hs hb hw hw' hu hq hv hl
  exact (poly18_high hb hw hw' h hd he hu hh.le hl).trans_le (poly18_compare hb hm hw hw')

end Selection
