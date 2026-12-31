import Quarter11Kernel
import Quarter11Sums
import Quarter11Quadrature
import Quarter11Lines
import Slide11Test

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
namespace Selection

variable {d : ℕ → Step11Data} {x y ρ : ℤ} {v : ℕ} {a : Option ℕ}

set_option maxHeartbeats 2000000 in
theorem quarter11_integrals 
    (hd : Quarter11Data (slide11At y) d) (hy : |slide11Value y| ≤ 3) (ha : a.getD 0 ≤ 55) :
    let t := slide11Tail d (a.getD 0) (55-a.getD 0)
    let u := zoneCutU (a.map zoneZ) (slide11Value y)
    let G := momentZoneG (fun _ => 3)
    Cert8In (slide11Slack t.1) (zoneQF G u (slide11Value y)) ∧
    Cert8In (slide11Slack t.2.1) (zoneQM G u (slide11Value y)) ∧
    Cert8In (slide11Slack t.2.2) (zoneQQ G u (slide11Value y)) := by
  have hs := cert8_tick_start ha
  rw [← cert8_cut_tick] at hs
  have hc : ZoneMark ((a.map zoneZ).getD (-10)) := by
    rw [cert8_cut_tick]
    refine ⟨?_, a.getD 0,ha,rfl⟩
    rw [← zoneZ_first]
    exact grid_panel_mono (Nat.zero_le _) ha
  rw [grid_fixed_start hc] at hs
  obtain ⟨hF,hM,hQ⟩ := quarter11_integer hs (slide11_in y)
  have hh := quarter11_accurate hc hy
  rw [← sharp10G3_zone] at hh
  have hb := ZonePlan.Accurate.cut gridRate_three hy (a := a.map zoneZ) hh
  rw [sharp10G3_zone] at hb
  obtain ⟨eF,eM,eQ⟩ := hb
  dsimp only
  rw [← quarter11_sums hd,sharp10G3_zone]
  exact ⟨hF.slide11_slack eF,hM.slide11_slack eM,hQ.slide11_slack eQ⟩

set_option maxHeartbeats 2400000 in
theorem quarter11_sign 
    (hd : Quarter11Data (slide11At y) d) (hy : |slide11Value y| ≤ 3) (ha : a.getD 0 ≤ 55)
    (ht : quarter11Test d y ρ a v = true) :
    Quarter11Sign (slide11Value y) (slide11Value ρ)
      (zoneCutU (a.map zoneZ) (slide11Value y)) (slide11Value v) := by
  obtain ⟨hF,hM,hQ⟩ := quarter11_integrals hd hy ha
  obtain ⟨hu,hq⟩ := slide11_cuts a y
  have hm := slide11_size v
  have hc : Cert8In (cert8BoxRat 750000 1000000) (750000/1000000) := by
    simpa only [Int.cast_ofNat] using cert8_box_rat 750000 1000000 (by decide)
  have hT := hm.mul ((hc.mul hm).add (slide11_in ρ))
  have hr := hQ.sub (hq.mul hF)
  have hD := hM.sub (hu.mul hF)
  have hk := momentZoneG_kernel gridRate_three
  simp only [Quarter11Sign,zoneQ_R hk,zoneQ_D hk,quarter11Target]
  exact slide11_covered ((hr.mul (hm.sub hu)).add (hD.mul (hq.sub hT))) ht

end Selection
