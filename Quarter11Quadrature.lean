import ZoneFull
import Sharp10Integer

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open Finset
theorem quarter11_accurate {c y : ℝ} (hc : ZoneMark c) (hy : |y| ≤ 3) :
    (zoneSchedule zoneW zoneX c).Accurate (sharp10G3) c y := by
  refine ⟨zoneSchedule_valid zone_fixed_rule hc,?_⟩
  intro i hi f hf
  change i < 55-zoneIndex c at hi
  have hlt : zoneIndex c + i < 55 := by omega
  have hr : PanelRange (zoneZ (zoneIndex c+i)) (zoneZ (zoneIndex c+i+1)) :=
    fun _ hz => grid_panel_rect hlt hz
  have hg : LocalWeight (sharp10G3) (zoneZ (zoneIndex c+i)) (zoneZ (zoneIndex c+i+1)) :=
    sharp10G3_panel hlt
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl
  · exact (strip_f_factor.panel hg hr hy).panel (zone_segment hlt).1
  · exact (strip_m_factor.panel hg hr hy).panel (zone_segment hlt).1
  exact (strip_q_factor.panel hg hr hy).panel (zone_segment hlt).1

theorem quarter11_boxes {c : ℝ} {k : ℕ} (hk : zoneIndex c = k) {f : Cert8Box → Cert8Box} {g : ℝ → ℝ}
    (hf : ∀ {a : Cert8Box} {x : ℝ}, Cert8In a x → Cert8In (f a) (g x)) :
    Cert8In (cert8BoxSum sharp10Weights k f)
      ((zoneSchedule zoneW zoneX c).value (fun t => sharp10G3 t * g t)) := by
  simp only [cert8BoxSum,ZonePlan.value,zoneQRule,zoneSchedule,
    hk]
  apply cert8_box_sum
  intro i _
  apply cert8_box_sum
  intro j _
  change Cert8In _ (gridFixedHalf (k+i) * zoneW j *
    (sharp10G3 (gridFixedPoint (k+i) j) * g (gridFixedPoint (k+i) j)))
  rw [← mul_assoc]
  exact (sharp10_weights (k+i) j).mul (hf (cert8_T (k+i) j))

theorem quarter11_integer {c : ℝ} {k : ℕ} (hk : zoneIndex c = k)
    {a : Cert8Box} {y : ℝ} (ha : Cert8In a y) :
    let P := zoneSchedule zoneW zoneX c
    Cert8In (cert8BoxF sharp10Weights k a) (P.value (zoneRawF sharp10G3 y)) ∧
    Cert8In (cert8BoxM sharp10Weights k a) (P.value (zoneRawM sharp10G3 y)) ∧
    Cert8In (cert8BoxR sharp10Weights k a) (P.value (zoneRawQ sharp10G3 y)) := by
  dsimp only [cert8BoxF,cert8BoxM,cert8BoxR,zoneRawF,zoneRawM,zoneRawQ]
  refine ⟨quarter11_boxes hk ?_,quarter11_boxes hk ?_,quarter11_boxes hk ?_⟩
  · intro b x hb
    exact (hb.sub ha).omega
  · intro b x hb
    exact (hb.sub ha).omega.mul (hb.sub ha).millsL
  intro b x hb
  exact (hb.sub ha).omega.mul (hb.sub ha).millsQ

end Selection
