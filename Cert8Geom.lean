import Cert8Cross
import GridFixedIndex
import ZoneQUniqueValues

/-! Directed integer boxes for the canonical nodes, panel coordinates
and weights, before applying the staircase distribution. -/
noncomputable section
namespace Selection

def cert8Bracket (l u d : ℤ) : Cert8Box :=
  cert8BoxDiv (l*cert8DenX) (u*cert8DenX) d

theorem cert8_bracket {l u d : ℤ} (hd : 0 < d) {x : ℝ}
    (hl : (l:ℝ)/d ≤ x) (hu : x ≤ (u:ℝ)/d) :
    Cert8In (cert8Bracket l u d) x := by
  have hp : (0:ℝ) < d := Int.cast_pos.mpr hd
  apply cert8_box_div hd
  · rw [Int.cast_mul,mul_right_comm x]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hl) (by positivity)
  rw [Int.cast_mul,mul_right_comm x]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hu) (by positivity)

def cert8X (j : Fin 64) :=
  cert8Bracket (zoneQBracket j.val) (zoneQBracket j.val+1) zoneQDen

def cert8W (j : Fin 64) :=
  cert8Bracket (zoneQWBracket j.val) (zoneQWBracket j.val+1) zoneQWDen

theorem cert8_X (j : Fin 64) : Cert8In (cert8X j) (zoneX j) := by
  have h := zoneQ_root_bounds zoneX_order zoneX_rule j
  apply cert8_bracket (by norm_num [zoneQDen] : (0:ℤ) < zoneQDen)
  · simpa using h.1
  simpa using h.2

theorem cert8_W (j : Fin 64) : Cert8In (cert8W j) (zoneW j) := by
  have h := zoneQ_weight_bounds zoneX_order zoneX_rule j
  apply cert8_bracket (by norm_num [zoneQWDen] : (0:ℤ) < zoneQWDen)
  · simpa using h.1
  simpa using h.2

def cert8Z (i : ℕ) := cert8BoxRat (zoneTick i) 3000

theorem cert8_Z (i : ℕ) : Cert8In (cert8Z i) (zoneZ i) := by
  simpa [cert8Z,zoneZ] using cert8_box_rat (zoneTick i) 3000 (by norm_num)

def cert8Panel (i : ℕ) := cert8BoxRat (zoneTick (i+1)-zoneTick i) 6000

theorem cert8_panel (i : ℕ) : Cert8In (cert8Panel i) (gridFixedHalf i) := by
  convert cert8_box_rat (zoneTick (i+1)-zoneTick i) 6000 (by norm_num) using 1
  rw [gridFixedHalf,zoneZ,zoneZ]
  push_cast
  ring

def cert8T (i : ℕ) (j : Fin 64) :=
  cert8BoxMul (cert8Panel i) (cert8X j) + cert8BoxRat (zoneTick (i+1)+zoneTick i) 6000

theorem cert8_T (i : ℕ) (j : Fin 64) : Cert8In (cert8T i j) (gridFixedPoint i j) := by
  apply ((cert8_panel i).mul (cert8_X j)).add
  convert cert8_box_rat (zoneTick (i+1)+zoneTick i) 6000 (by norm_num) using 1
  rw [zoneZ,zoneZ]
  push_cast
  ring

end Selection
