import ZoneHol
import ZoneLedger

/-! The large outer bound follows from smaller bounds on the individual
truncated moments and the supporting cut. -/
noncomputable section
open Real
namespace Selection

theorem zone_hol_nn (a : ℝ) (ha : 0 ≤ a) : ZoneHol (fun _ => a) a := by
  simpa only [abs_of_nonneg ha] using zone_hol_const a

theorem zone_hol_weight : ZoneHol zoneWeight (1+0.091*5^2/2) := by
  have h := (zone_hol_nn 1 (by norm_num)).sub (((zone_hol_nn 0.091 (by norm_num)).mul zone_hol_coord.sq).mul
    (zone_hol_nn (2⁻¹) (by norm_num)))
  unfold zoneWeight
  simp only [div_eq_mul_inv]
  norm_num at h ⊢
  exact h

theorem zone_hol_tail {f m : ℝ → ℝ} (hf : ZoneHol f (10^6)) (hm : ZoneHol m (10^6)) :
    ZoneRing (fun y => zoneLastScalar y (f y) (m y)) := by
  have h := zone_hol_exp.mul ((zone_hol_weight.mul
    (((zone_hol_nn 0.23 (by norm_num)).mul hm.sq).sub hf.sq)).add
      ((((zone_hol_nn 0.091 (by norm_num)).mul zone_hol_coord).mul hm).mul hf))
  exact h.ring (by norm_num)

theorem zone_hol_line {f m q u v a b : ℝ → ℝ}
    (hf : ZoneHol f (10^6)) (hm : ZoneHol m (10^6)) (hq : ZoneHol q (10^6))
    (hu : ZoneHol u 40) (hv : ZoneHol v 2000)
    (ha : ZoneHol a (10^6)) (hb : ZoneHol b (10^6)) :
    ZoneRing (fun y => zoneScalar y (m y-u y*f y) (q y-v y*f y)
      (u y) (v y) (a y) (b y)) := by
  have hd := hm.sub (hu.mul hf)
  have hr := hq.sub (hv.mul hf)
  have he := ((hr.mul (hb.sub (hu.mul ha))).mul ha).add
    (hd.mul ((hv.mul ha.sq).sub ((zone_hol_nn 0.77 (by norm_num)).mul hb.sq)))
  have h := zone_hol_exp.mul ((zone_hol_weight.mul he).add
    (((((zone_hol_nn 0.091 (by norm_num)).mul zone_hol_coord).mul hb).mul ha).mul hd))
  exact h.ring (by norm_num)

def ZoneEndHol (G : ℝ → ℝ) (b : ℝ) :=
  ZoneHol (momentZoneF G b) (10^6) ∧ ZoneHol (momentZoneM G b) (10^6)

def ZoneOuter (G : ℝ → ℝ) : ZoneJob → Prop
  | .line a b =>
    ZoneHol (fun y => zoneQF G (zoneCutU a y) y) (10^6) ∧
    ZoneHol (fun y => zoneQM G (zoneCutU a y) y) (10^6) ∧
    ZoneHol (fun y => zoneQQ G (zoneCutU a y) y) (10^6) ∧
    ZoneHol (zoneCutU a) 40 ∧ ZoneHol (fun y => momentZoneQ (zoneCutU a y)) 2000 ∧
    ZoneEndHol G b
  | .tail b => ZoneEndHol G b

theorem zone_outer_ring {G : ℝ → ℝ} (hk : MomentZoneKernel G) {j : ZoneJob}
    (h : ZoneOuter G j) : ZoneRing (zoneTruth G j) := by
  cases j with
  | tail b =>
    rw [ZoneOuter] at h
    exact zone_hol_tail h.1 h.2
  | line a b =>
    rw [ZoneOuter] at h
    obtain ⟨hf,hm,hq,hu,hv,ha,hb⟩ := h
    simp only [zoneTruth,zoneEntry,zoneQ_D hk,zoneQ_R hk]
    exact zone_hol_line hf hm hq hu hv ha hb

end Selection
