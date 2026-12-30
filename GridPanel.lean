import GridRate
import MomentZonePiece
import ZoneMesh
import RingRect

/-! Every rate jump is an endpoint of the exact panel mesh. The
normalising constant of the power law is fixed at the right endpoint. -/
noncomputable section
open Set
namespace Selection

theorem grid_panel_mono {a b : ℕ} (h : a ≤ b) (hb : b ≤ 55) :
    zoneZ a ≤ zoneZ b := by
  induction b with
  | zero =>
    have h0 : a = 0 := by omega
    rw [h0]
  | succ b ih =>
    by_cases he : a = b+1
    · rw [he]
    exact (ih (by omega) (by omega)).trans (zone_segment (i := b) (by omega)).1.le

def GridPanelFlat (r : ℝ → ℝ) : Prop :=
  ∀ i : ℕ, i < 55 → ∀ t ∈ Ioo (zoneZ i) (zoneZ (i+1)), r t = r (zoneZ i)

theorem grid_panel_lift {k : ℕ} {r : ℝ → ℝ} {v L : ℝ}
    (hk : k ≤ 55) (hv : zoneZ k = v) (hr : GridPanelFlat r) :
    GridPanelFlat (gridLift r v L) := by
  intro i hi t ht
  unfold gridLift
  rw [hr i hi t ht,← hv]
  by_cases h : k ≤ i
  · have hle := grid_panel_mono h hi.le
    rw [if_pos hle,if_pos (hle.trans ht.1.le)]
  have hu := ht.2.trans_le (grid_panel_mono (by omega : i+1 ≤ k) hk)
  rw [if_neg (not_le_of_gt hu),if_neg (not_le_of_gt (ht.1.trans hu))]

set_option maxHeartbeats 2000000 in
theorem grid_panel_flat : GridPanelFlat gridRate := by
  unfold gridRate
  refine grid_panel_lift (k := 43) (by decide)
    (by rw [zoneZ,show zoneTick 43 = 9000 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 42) (by decide)
    (by rw [zoneZ,show zoneTick 42 = 8250 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 41) (by decide)
    (by rw [zoneZ,show zoneTick 41 = 7500 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 40) (by decide)
    (by rw [zoneZ,show zoneTick 40 = 6750 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 39) (by decide)
    (by rw [zoneZ,show zoneTick 39 = 6000 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 38) (by decide)
    (by rw [zoneZ,show zoneTick 38 = 5250 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 37) (by decide)
    (by rw [zoneZ,show zoneTick 37 = 4500 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 36) (by decide)
    (by rw [zoneZ,show zoneTick 36 = 3750 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 35) (by decide)
    (by rw [zoneZ,show zoneTick 35 = 3000 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 33) (by decide)
    (by rw [zoneZ,show zoneTick 33 = 2250 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 31) (by decide)
    (by rw [zoneZ,show zoneTick 31 = 1500 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 25) (by decide)
    (by rw [zoneZ,show zoneTick 25 = 750 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 19) (by decide)
    (by rw [zoneZ,show zoneTick 19 = 0 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 17) (by decide)
    (by rw [zoneZ,show zoneTick 17 = -750 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 15) (by decide)
    (by rw [zoneZ,show zoneTick 15 = -1500 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 13) (by decide)
    (by rw [zoneZ,show zoneTick 13 = -2250 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 12) (by decide)
    (by rw [zoneZ,show zoneTick 12 = -3000 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 10) (by decide)
    (by rw [zoneZ,show zoneTick 10 = -3750 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 9) (by decide)
    (by rw [zoneZ,show zoneTick 9 = -4500 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 7) (by decide)
    (by rw [zoneZ,show zoneTick 7 = -5250 by decide]; norm_num) ?_
  refine grid_panel_lift (k := 6) (by decide)
    (by rw [zoneZ,show zoneTick 6 = -6000 by decide]; norm_num) ?_
  exact fun _ _ _ _ => rfl

theorem grid_panel_power {i : ℕ} (hi : i < 55) :
    ∃ c p : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < p ∧ p ≤ 4 ∧
      ∀ t ∈ Icc (zoneZ i) (zoneZ (i+1)), momentZoneG gridRate t = c * (gaussianPhi t)^p := by
  let p := gridRate (zoneZ i)
  let c := momentZoneG gridRate (zoneZ (i+1)) / tiltR p (zoneZ (i+1))
  have hle := (zone_segment hi).1.le
  have hp : p ≤ gridRate (zoneZ (i+1)) := gridRate_valid.1 hle
  have hh := momentZoneG_piece gridRate_valid hle hp (grid_panel_flat i hi)
  refine ⟨c,p,hh.1,hh.2.1,lt_of_lt_of_le (by norm_num : (0:ℝ) < 3)
    (gridRate_valid.2.1 _),(gridRate_valid.2.2 _).trans (momentZoneEnv_cap _),?_⟩
  intro t ht
  have he := momentZoneG_piece gridRate_valid ht.2 hp
    (fun s hs => grid_panel_flat i hi s ⟨ht.1.trans_lt hs.1,hs.2⟩)
  rw [Real.rpow_def_of_pos (gaussianPhi_pos t),mul_comm _ p]
  exact he.2.2

theorem grid_panel_rect {i : ℕ} (hi : i < 55) {z : ℂ}
    (hz : ringRect (zoneZ i) (zoneZ (i+1)) (7/2) z) :
    |z.im| < 1.21 ∧ ∀ y : ℝ, |y| ≤ 3 → |z.re-y| ≤ 25 := by
  have h0 := grid_panel_mono (Nat.zero_le i) hi.le
  have h1 := grid_panel_mono (show i+1 ≤ 55 by omega) le_rfl
  rw [zoneZ_first] at h0
  rw [zoneZ_last] at h1
  obtain ⟨hl,hw⟩ := zone_segment hi
  obtain ⟨hr,him⟩ := hz
  norm_num at hr him
  refine ⟨by linarith only [him,hw],?_⟩
  intro y hy
  rw [abs_le] at hy hr ⊢
  constructor <;> linarith only [hr.1,hr.2,hy.1,hy.2,hw,h0,h1,hl]

end Selection
