import GridFixedPanels

/-! Integer input tables in thousandths and the same indexing convention
as analytic257.py. A panel takes the rate indexed by the number of jumps
at or to the left of its starting point. -/
noncomputable section
namespace Selection

def gridFixedCuts1000 : List ℤ :=
  [-2000,-1750,-1500,-1250,-1000,-750,-500,-250,0,250,500,750,1000,
    1250,1500,1750,2000,2250,2500,2750,3000]

def gridFixedRates1000 : List ℤ :=
  [3000,3389,3409,3431,3454,3478,3503,3529,3555,3581,3606,3630,
    3652,3672,3690,3705,3718,3729,3738,3745,3751,3755]

def gridFixedScale (n : ℤ) : ℝ := (n:ℝ)/1000

set_option maxHeartbeats 1000000 in
theorem grid_fixed_input :
    gridFixedRows.map Prod.fst = gridFixedCuts1000.map gridFixedScale ∧
    ((3:ℝ) :: gridFixedRows.map Prod.snd) = gridFixedRates1000.map gridFixedScale := by
  norm_num [gridFixedRows,gridFixedCuts1000,gridFixedRates1000,gridFixedScale]

def gridFixedCount (z : ℝ) : List ℝ → ℕ
  | [] => 0
  | a::rest => if a ≤ z then gridFixedCount z rest + 1 else gridFixedCount z rest

def gridFixedIndex (i : ℕ) := gridFixedCount (zoneZ i) (gridFixedCuts1000.map gridFixedScale)

variable {u p z : ℝ} {xs : List (ℝ × ℝ)}

theorem grid_fixed_count_zero (h : GridFixedOrdered u p xs) (hz : z < u) :
    gridFixedCount z (xs.map Prod.fst) = 0 := by
  induction xs generalizing u p with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨a,q⟩ := v
    rw [GridFixedOrdered] at h
    have ha := hz.trans_le h.1
    simp only [List.map_cons,gridFixedCount,if_neg ha.not_le]
    exact ih h.2.2 ha

theorem grid_fixed_lookup_index (h : GridFixedOrdered u p xs) (z : ℝ) :
    let k := gridFixedCount z (xs.map Prod.fst)
    let q := (p::xs.map Prod.snd).getD k 0
    gridFixedLookup z p xs = (gridFixedFactor q (xs.drop k),q) := by
  induction xs generalizing u p with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨a,q⟩ := v
    rw [GridFixedOrdered] at h
    by_cases ha : a ≤ z
    · simp only [List.map_cons,gridFixedCount,gridFixedLookup,if_pos ha]
      exact ih h.2.2
    simp only [List.map_cons,gridFixedCount,gridFixedLookup,if_neg ha,
      grid_fixed_count_zero h.2.2 (lt_of_not_ge ha)]
    rfl

theorem grid_fixed_script (i : ℕ) :
    let k := gridFixedIndex i
    let q := (gridFixedRates1000.map gridFixedScale).getD k 0
    gridFixedPanelFactor i = gridFixedFactor q (gridFixedRows.drop k) ∧
      gridFixedPanelRate i = q := by
  have h := grid_fixed_lookup_index grid_fixed_ordered (zoneZ i)
  rw [grid_fixed_input.1,grid_fixed_input.2] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

end Selection
