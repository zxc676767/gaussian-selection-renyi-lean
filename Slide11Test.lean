import Slide11Fine
import Slide11Lines
import Slide11Quadrature
import Slide11Sums

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {d : ℕ → Step11Data} {x y ρ : ℤ} {v : ℕ} {a : Option ℕ}

theorem slide11_in (x : ℤ) : Cert8In (slide11At x) (slide11Value x) := by
  simpa only [Int.cast_ofNat] using cert8_box_rat x 10000000 (by decide)

theorem slide11_size (v : ℕ) : Cert8In (slide11Size v) (slide11Value v) := slide11_in _

theorem slide11_covered {x : ℝ} {X : Cert8Box} (h : Cert8In X x) (hp : decide (0 < X.1) = true) :
    0 < x := by
  apply pos_of_mul_pos_left _ cert8_denpos.le
  exact lt_of_lt_of_le (by exact_mod_cast of_decide_eq_true hp) h.1

set_option maxHeartbeats 2000000 in
theorem slide11_integrals (hw : Cert8WeightSpec slide11W)
    (hd : Slide11Data (slide11At y) d) (hy : |slide11Value y| ≤ 3) (ha : a.getD 0 ≤ 55) :
    let t := slide11Tail d (a.getD 0) (55-a.getD 0)
    let u := zoneCutU (a.map zoneZ) (slide11Value y)
    let G := momentZoneG gridRate
    Cert8In (slide11Slack t.1) (zoneQF G u (slide11Value y)) ∧
    Cert8In (slide11Slack t.2.1) (zoneQM G u (slide11Value y)) ∧
    Cert8In (slide11Slack t.2.2) (zoneQQ G u (slide11Value y)) := by
  have hs := cert8_tick_start ha
  rw [← cert8_cut_tick] at hs
  obtain ⟨hF,hM,hQ⟩ := cert8_moments hw hs (slide11_in y)
  obtain ⟨eF,eM,eQ⟩ := slide11_error ha hy
  dsimp only
  rw [← slide11_sums hd]
  exact ⟨hF.slide11_slack eF,hM.slide11_slack eM,hQ.slide11_slack eQ⟩

theorem slide11_cuts (a : Option ℕ) (y : ℤ) :
    let u := zoneCutU (a.map zoneZ) (slide11Value y)
    Cert8In (slide11CutL a (slide11At y)) u ∧
    Cert8In (slide11CutQ a (slide11At y)) (momentZoneQ u) := by
  dsimp only
  rw [grid_fixed_cut]
  cases a with
  | none => exact cert8_cuts none (slide11_in y)
  | some k => exact cert8_cuts (some k) (slide11_in y)

set_option maxHeartbeats 2400000 in
theorem slide11_sign (hw : Cert8WeightSpec slide11W)
    (hd : Slide11Data (slide11At y) d) (hy : |slide11Value y| ≤ 3) (ha : a.getD 0 ≤ 55)
    (ht : slide11FineTest d y ρ a v = true) :
    Slide11Sign (slide11Value y) (slide11Value ρ)
      (zoneCutU (a.map zoneZ) (slide11Value y)) (slide11Value v) := by
  obtain ⟨hF,hM,hQ⟩ := slide11_integrals hw hd hy ha
  obtain ⟨hu,hq⟩ := slide11_cuts a y
  have hm := slide11_size v
  have hc : Cert8In (cert8BoxRat 770000 1000000) (770000/1000000) := by
    simpa only [Int.cast_ofNat] using cert8_box_rat 770000 1000000 (by decide)
  have hT := hm.mul ((hc.mul hm).add (slide11_in ρ))
  have hr := hQ.sub (hq.mul hF)
  have hD := hM.sub (hu.mul hF)
  have hk := momentZoneG_kernel gridRate_valid
  simp only [Slide11Sign,zoneQ_R hk,zoneQ_D hk,slide11Target]
  exact slide11_covered ((hr.mul (hm.sub hu)).add (hD.mul (hq.sub hT))) ht

end Selection
