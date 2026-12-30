import GridFixedSum

/-! Select the script's normalizing factor and rate once per panel, by
counting all cutoffs at or below the left endpoint. -/
noncomputable section
open Set Real
namespace Selection

def gridFixedLookup (z p : ℝ) : List (ℝ × ℝ) → ℝ × ℝ
  | [] => (1,p)
  | (a,q)::xs => if a ≤ z then gridFixedLookup z q xs
    else (gridFixedFactor p ((a,q)::xs),p)

theorem grid_fixed_lookup_rate {u p : ℝ} {xs : List (ℝ × ℝ)}
    (h : GridFixedOrdered u p xs) (r : ℝ → ℝ) {z : ℝ} (hz : r z = p) :
    gridFixedFold r xs z = (gridFixedLookup z p xs).2 := by
  induction xs generalizing u p r with
  | nil => exact hz
  | cons v vs ih =>
    obtain ⟨a,q⟩ := v
    rw [GridFixedOrdered] at h
    rw [gridFixedFold,gridFixedLookup]
    by_cases ha : a ≤ z
    · rw [if_pos ha]
      apply ih h.2.2
      rw [gridLift,if_pos ha,hz,max_eq_right h.2.1]
    rw [if_neg ha,grid_fixed_unchanged h.2.2 _ (lt_of_not_ge ha),
      gridLift,if_neg ha,hz]

theorem grid_fixed_lookup_power {u p : ℝ} {xs : List (ℝ × ℝ)}
    (h : GridFixedOrdered u p xs) (z : ℝ) :
    gridFixedPower p xs z =
      (gridFixedLookup z p xs).1 * (gaussianPhi z)^(gridFixedLookup z p xs).2 := by
  induction xs generalizing u p with
  | nil => simp [gridFixedPower,gridFixedLookup]
  | cons v vs ih =>
    obtain ⟨a,q⟩ := v
    rw [GridFixedOrdered] at h
    rw [gridFixedPower,gridFixedLookup]
    rcases lt_trichotomy z a with hz|rfl|hz
    · rw [if_neg hz.not_le,if_neg hz.asymm]
    · rw [if_neg (lt_irrefl _),if_pos le_rfl,← ih h.2.2,grid_fixed_at h.2.2,
        gridFixedFactor,Real.rpow_sub (gaussianPhi_pos _),mul_assoc,
        div_mul_cancel₀ _ (rpow_pos_of_pos (gaussianPhi_pos _) _).ne']
    rw [if_pos hz,if_pos hz.le,ih h.2.2]

def gridFixedPanelFactor (i : ℕ) := (gridFixedLookup (zoneZ i) 3 gridFixedRows).1
def gridFixedPanelRate (i : ℕ) := (gridFixedLookup (zoneZ i) 3 gridFixedRows).2

theorem grid_fixed_panel_rate (i : ℕ) : gridRate (zoneZ i) = gridFixedPanelRate i := by
  rw [grid_fixed_rate]
  exact grid_fixed_lookup_rate grid_fixed_ordered _ rfl

theorem grid_fixed_panel {i : ℕ} (hi : i < 55) {t : ℝ}
    (ht : t ∈ Icc (zoneZ i) (zoneZ (i+1))) :
    gridFixedG t = gridFixedPanelFactor i * (gaussianPhi t)^(gridFixedPanelRate i) := by
  have hle := (zone_segment hi).1.le
  have hp := gridRate_valid.1 hle
  have hl := (momentZoneG_piece gridRate_valid hle hp (grid_panel_flat i hi)).2.2
  have hr := (momentZoneG_piece gridRate_valid ht.2 hp
    (fun s hs => grid_panel_flat i hi s ⟨ht.1.trans_lt hs.1,hs.2⟩)).2.2
  have he : gridFixedG (zoneZ i) =
      gridFixedPanelFactor i * (gaussianPhi (zoneZ i))^(gridFixedPanelRate i) :=
    grid_fixed_lookup_power grid_fixed_ordered _
  rw [← grid_fixed_G,hl,grid_fixed_rpow _ (zoneZ i),← grid_fixed_panel_rate] at he
  have hw := mul_right_cancel₀ (rpow_pos_of_pos (gaussianPhi_pos _) _).ne' he
  rw [← grid_fixed_G,hr,hw,grid_fixed_rpow,grid_fixed_panel_rate]

theorem grid_fixed_point {i : ℕ} (hi : i < 55) (j : Fin 64) :
    gridFixedPoint i j ∈ Ioo (zoneZ i) (zoneZ (i+1)) := by
  have hp : 0 < gridFixedHalf i := half_pos (sub_pos.mpr (zone_segment hi).1)
  have hl := mul_lt_mul_of_pos_left (zoneX_interior j).1 hp
  have hu := mul_lt_mul_of_pos_left (zoneX_interior j).2 hp
  unfold gridFixedPoint
  unfold gridFixedHalf at hl hu ⊢
  constructor <;> linarith only [hl,hu]

def gridFixedPanelWeight (i : ℕ) (j : Fin 64) :=
  gridFixedHalf i * zoneW j * gridFixedPanelFactor i *
    (gaussianPhi (gridFixedPoint i j))^(gridFixedPanelRate i)

theorem grid_fixed_panel_weight {i : ℕ} (hi : i < 55) (j : Fin 64) :
    gridFixedWeight i j = gridFixedPanelWeight i j := by
  rw [gridFixedWeight,grid_fixed_panel hi (Ioo_subset_Icc_self (grid_fixed_point hi j)),
    gridFixedPanelWeight,mul_assoc (gridFixedHalf i * zoneW j)]

theorem grid_fixed_panel_sum (c : ℝ) (f : ℝ → ℝ) :
    gridFixedSum c f =
      ∑ i ∈ Finset.range (55-gridFixedStart c), ∑ j : Fin 64,
        gridFixedPanelWeight (gridFixedStart c+i) j * f (gridFixedPoint (gridFixedStart c+i) j) := by
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
  have hl := Finset.mem_range.mp hi
  rw [grid_fixed_panel_weight (show gridFixedStart c+i < 55 by omega)]

end Selection
