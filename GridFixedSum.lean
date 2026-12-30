import GridFixed
import ZoneIndices

/-! Every entry of the node table is obtained from the fixed finite
staircase formula, the canonical 64-point rule and an explicit suffix
of the 55-panel mesh. The inverse Mills coordinate is eliminated too. -/
noncomputable section
open Real Finset
namespace Selection

def gridFixedStart (c : ℝ) := ((range 55).filter fun i => zoneZ i < c).card

theorem grid_fixed_start {c : ℝ} (hc : ZoneMark c) : gridFixedStart c = zoneIndex c := by
  obtain ⟨hi,he⟩ := zone_index hc
  have h : (range 55).filter (fun i => zoneZ i < c) = range (zoneIndex c) := by
    ext i
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨hi',hlt⟩
      by_contra! hle
      exact hlt.not_le (he.symm.trans_le (grid_panel_mono hle hi'.le))
    intro hlt
    exact ⟨hlt.trans_le hi,(zone_mesh_strict hlt hi).trans_eq he⟩
  rw [gridFixedStart,h,card_range]

def gridFixedHalf (i : ℕ) := (zoneZ (i+1) - zoneZ i)/2

def gridFixedPoint (i : ℕ) (j : Fin 64) :=
  gridFixedHalf i * zoneX j + (zoneZ (i+1) + zoneZ i)/2

def gridFixedWeight (i : ℕ) (j : Fin 64) :=
  gridFixedHalf i * zoneW j * gridFixedG (gridFixedPoint i j)

def gridFixedSum (c : ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ range (55-gridFixedStart c), ∑ j : Fin 64,
    gridFixedWeight (gridFixedStart c+i) j * f (gridFixedPoint (gridFixedStart c+i) j)

theorem grid_fixed_sum {c : ℝ} (hc : ZoneMark c) (f : ℝ → ℝ) :
    (zoneSchedule zoneW zoneX c).value (fun t => momentZoneG gridRate t * f t) =
    gridFixedSum c f := by
  simp only [ZonePlan.value,zoneQRule,zoneSchedule,gridFixedSum,grid_fixed_start hc]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [grid_fixed_G,gridFixedWeight,gridFixedPoint,gridFixedHalf,mul_assoc,add_assoc]

def gridFixedF (c y : ℝ) := gridFixedSum c (fun t => gaussianOmega (t-y))
def gridFixedM (c y : ℝ) :=
  gridFixedSum c (fun t => gaussianOmega (t-y)*millsL (t-y))
def gridFixedQ (c y : ℝ) :=
  gridFixedSum c (fun t => gaussianOmega (t-y)*millsQ (t-y))

theorem grid_fixed_F {c : ℝ} (hc : ZoneMark c) (y : ℝ) :
    (zoneSchedule zoneW zoneX c).value (zoneRawF (momentZoneG gridRate) y) =
    gridFixedF c y := grid_fixed_sum hc (fun t => gaussianOmega (t-y))

theorem grid_fixed_M {c : ℝ} (hc : ZoneMark c) (y : ℝ) :
    (zoneSchedule zoneW zoneX c).value (zoneRawM (momentZoneG gridRate) y) =
    gridFixedM c y := grid_fixed_sum hc (fun t => gaussianOmega (t-y)*millsL (t-y))

theorem grid_fixed_Q {c : ℝ} (hc : ZoneMark c) (y : ℝ) :
    (zoneSchedule zoneW zoneX c).value (zoneRawQ (momentZoneG gridRate) y) =
    gridFixedQ c y := grid_fixed_sum hc (fun t => gaussianOmega (t-y)*millsQ (t-y))

def gridFixedCutQ (a : Option ℝ) (y : ℝ) := match a with
  | none => 0
  | some t => millsQ (t-y)

theorem grid_fixed_cut (a : Option ℝ) (y : ℝ) :
    momentZoneQ (zoneCutU a y) = gridFixedCutQ a y := by
  cases a with
  | none => simp [gridFixedCutQ,zoneCutU,momentZoneQ]
  | some t => exact momentZoneQ_mills _

def gridFixedValue : ZoneJob → ℝ → ℝ
  | .line a b, y =>
    let u := zoneCutU a y
    let q := gridFixedCutQ a y
    let c := a.getD (-10)
    let f := gridFixedF c y
    zoneScalar y (gridFixedM c y-u*f) (gridFixedQ c y-q*f) u q (gridFixedF b y) (gridFixedM b y)
  | .tail b, y => zoneLastScalar y (gridFixedF b y) (gridFixedM b y)

theorem grid_fixed_value {j : ZoneJob} (hj : j ∈ zoneJobs) (y : ℝ) :
    zoneApproxValue (momentZoneG gridRate) (zoneSchedule zoneW zoneX) j y =
    gridFixedValue j y := by
  have hm := zone_marked_all j hj
  cases j with
  | tail b =>
    rw [zoneMarked] at hm
    simp only [zoneApproxValue,gridFixedValue,grid_fixed_F hm,grid_fixed_M hm]
  | line a b =>
    rw [zoneMarked] at hm
    obtain ⟨_,ha,hb⟩ := hm
    simp only [zoneApproxValue,gridFixedValue,grid_fixed_cut,grid_fixed_F ha,
      grid_fixed_M ha,grid_fixed_Q ha,grid_fixed_F hb,grid_fixed_M hb]

def gridFixedTable (j : ZoneJob) (k : ℕ) := gridFixedValue j (3*cos (zoneAngle 384 k))

theorem grid_fixed_actual {j : ZoneJob} (hj : j ∈ zoneJobs) : zoneActual j = gridFixedTable j :=
  funext fun k => grid_fixed_value hj (3*cos (zoneAngle 384 k))

def gridFixedNormalized (j : ZoneJob) :=
  zoneD 8192 (zoneLift 8192 384 (zoneCoeff 384 (gridFixedTable j)))

theorem grid_fixed_normalized {j : ZoneJob} (hj : j ∈ zoneJobs) :
    zoneNormalized j = gridFixedNormalized j := by
  rw [zoneNormalized,grid_fixed_actual hj,gridFixedNormalized]

theorem grid_fixed_row (i : Fin 32) : ZoneRow i ↔
    ∀ k : Fin 8193, (1:ℝ)/10^18 ≤ gridFixedNormalized (zoneJobAt i) k := by
  rw [ZoneRow,grid_fixed_normalized (zoneJobAt_mem i)]

end Selection
