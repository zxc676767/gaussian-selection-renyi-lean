import GridFixedPanels

/-! Integer ticks and integer rate increments with the same choice of sides at jumps. -/
noncomputable section
namespace Selection

def cert8Steps : List (ℤ × ℕ) :=
  [(-2000,389),(-1750,20),(-1500,22),(-1250,23),(-1000,24),(-750,25),(-500,26),(-250,26),(0,26),(250,25),(500,24),(750,22),(1000,20),(1250,18),(1500,15),(1750,13),(2000,11),(2250,9),(2500,7),(2750,6),(3000,4)]

def cert8Sweep (z : ℤ) (b : ℕ) : List (ℤ × ℕ) → ℕ × List (ℤ × ℕ)
  | [] => (b,[])
  | (a,d)::xs => if 3*a ≤ z then cert8Sweep z (b+d) xs else (b,(a,d)::xs)

def cert8PanelRate (i : ℕ) := (cert8Sweep (zoneTick i) 3000 cert8Steps).1
def cert8Remaining (i : ℕ) := (cert8Sweep (zoneTick i) 3000 cert8Steps).2

def rates8Rows (b : ℕ) : List (ℤ × ℕ) → List (ℝ × ℝ)
  | [] => []
  | (a,d)::xs => ((a:ℝ)/1000,((b+d:ℕ):ℝ)/1000)::rates8Rows (b+d) xs

def rates8Term (a : ℤ × ℕ) := (gaussianPhi ((a.1:ℝ)/1000))^((a.2:ℝ)/1000)

set_option maxHeartbeats 1400000 in
theorem rates8_rows : gridFixedRows = rates8Rows 3000 cert8Steps := by
  norm_num [gridFixedRows,rates8Rows,cert8Steps]

theorem rates8_factor (b : ℕ) (xs : List (ℤ × ℕ)) :
    gridFixedFactor ((b:ℝ)/1000) (rates8Rows b xs) = (xs.map rates8Term).prod := by
  induction xs generalizing b with
  | nil => rfl
  | cons u xs ih =>
    obtain ⟨a,d⟩ := u
    have e : ((b+d:ℕ):ℝ)/1000-(b:ℝ)/1000 = (d:ℝ)/1000 := by
      rw [Nat.cast_add]
      ring
    simp only [rates8Rows,gridFixedFactor,ih,e,List.map_cons,List.prod_cons]
    exact mul_comm _ _

theorem rates8_lookup (z : ℤ) (b : ℕ) (xs : List (ℤ × ℕ)) :
    gridFixedLookup ((z:ℝ)/3000) ((b:ℝ)/1000) (rates8Rows b xs) =
      (((cert8Sweep z b xs).2.map rates8Term).prod,((cert8Sweep z b xs).1:ℝ)/1000) := by
  induction xs generalizing b with
  | nil => rfl
  | cons u xs ih =>
    obtain ⟨a,d⟩ := u
    have e : (a:ℝ)/1000 ≤ (z:ℝ)/3000 ↔ 3*a ≤ z := by
      have e' : (3:ℝ)*a ≤ z ↔ 3*a ≤ z := by norm_cast
      rw [← e']
      constructor <;> intro h <;> linarith only [h]
    rw [rates8Rows,gridFixedLookup,cert8Sweep]
    by_cases h : 3*a ≤ z
    · rw [if_pos (e.mpr h),if_pos h]
      exact ih _
    · rw [if_neg (mt e.mp h),if_neg h]
      exact congrArg (fun t => (t,(b:ℝ)/1000)) (rates8_factor b ((a,d)::xs))

theorem rates8_script (i : ℕ) :
    gridFixedLookup (zoneZ i) 3 gridFixedRows =
      (((cert8Remaining i).map rates8Term).prod,((cert8PanelRate i):ℝ)/1000) := by
  rw [rates8_rows]
  have he := rates8_lookup (zoneTick i) 3000 cert8Steps
  rw [show ((3000:ℕ):ℝ)/1000 = 3 by norm_num] at he
  exact he

theorem cert8_panel_rate (i : ℕ) : gridFixedPanelRate i = (cert8PanelRate i:ℝ)/1000 :=
  congrArg Prod.snd (rates8_script i)

theorem cert8_panel_factor (i : ℕ) :
    gridFixedPanelFactor i =
      ((cert8Remaining i).map (fun a => (gaussianPhi ((a.1:ℝ)/1000))^((a.2:ℝ)/1000))).prod :=
  congrArg Prod.fst (rates8_script i)

end Selection
