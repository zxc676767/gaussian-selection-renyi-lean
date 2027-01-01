import Run18FloorBelow
import Run18FloorReduction
import Run18FloorMargin
import Run18FloorObstacle

/-! Theorem 35, the supremum over all dimensions. The exclusion uses
explicit slack and works without assuming the supremum is attained. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace Selection

theorem Floor18Margin.exclude {w z c b h : ℝ} (hm : Floor18Margin w z c)
    (hb : 0 < b) (hu : b ≤ 1/4) (ht : b*(13/c+3)^2 < w)
    (hw : floor18Z ≤ w) (hh : w ≤ 2*b*h) : ¬Floor18Bad b h := by
  intro he
  obtain ⟨S,x,hs,hx,hl,hr,ha⟩ := floor18_reduction hw hb hu hh he
  obtain ⟨hv,hg⟩ := hm.force hb ht hs hl hr
  exact (floor18_obstacle hm.high hm.low hm.gap hb hs hx hv hg).not_le ha

theorem floor18_above {w : ℝ} (hw : floor18Z < w) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), 2*b*floor18Star b ≤ w := by
  obtain ⟨z,hz,hz'⟩ := exists_between hw
  let c := min (1/4) (min (floor18G z/z) ((w-z)/(4*z)))
  have hm : Floor18Margin w z c := floor18_margin hz hz'
  have hb : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs := hb.mul_const ((13/c+3)^2)
  rw [zero_mul] at hs
  have hp := floor18_z_pos.trans hw
  filter_upwards [self_mem_nhdsWithin,(tendsto_order.mp hb).2 (1/4) (by norm_num),
    (tendsto_order.mp hs).2 _ hp] with b hb' hu ht
  have hb0 : 0 < b := hb'
  have he := mul_pos (by norm_num : (0:ℝ) < 2) hb0
  rw [mul_comm,←le_div_iff₀ he]
  apply csSup_le (floor18_nonempty b)
  rintro h (rfl|hh)
  · exact (div_pos hp he).le
  apply le_of_not_gt
  intro h'
  exact hm.exclude hb0 hu.le ht hw.le
    ((div_lt_iff₀ he).mp h' |>.le.trans_eq (mul_comm _ _)) hh

theorem floor18_star :
    Tendsto (fun b : ℝ => 2*b*floor18Star b) (𝓝[>] 0) (𝓝 floor18Z) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨u,hu,hz⟩ := exists_between (max_lt_iff.mpr ⟨ht,floor18_z_pos⟩)
    exact (floor18_below ((le_max_right _ _).trans_lt hu) hz).mono fun _ h =>
      ((le_max_left _ _).trans_lt hu).trans_le h
  intro w hw
  obtain ⟨z,hz,hz'⟩ := exists_between hw
  exact (floor18_above hz).mono fun _ h => h.trans_lt hz'

end Selection
