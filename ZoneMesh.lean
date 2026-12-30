import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Exact panel boundaries in units of 1/3000. -/
noncomputable section
namespace Selection

def zoneTick (i : ℕ) : ℤ :=
  [-30000,-26000,-22000,-18000,-14000,-10000,-6000,-5250,-4875,-4500,-3750,-3375,-3000,-2250,-2025,-1500,-1125,-750,-600,0,225,450,570,675,720,750,780,840,900,1050,1200,1500,1875,2250,2400,3000,3750,4500,5250,6000,6750,7500,8250,9000,10500,15000,19500,24000,28500,33000,37500,42000,46500,51000,55500,60000].getD i 0

def zoneZ (i : ℕ) : ℝ := (zoneTick i : ℝ) / 3000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem zone_mesh_int :
    ∀ i : Fin 55, 0 < zoneTick (i.val+1)-zoneTick i.val ∧
      zoneTick (i.val+1)-zoneTick i.val ≤ 4500 := by decide

theorem zone_segment {i : ℕ} (hi : i < 55) :
    zoneZ i < zoneZ (i+1) ∧ zoneZ (i+1) - zoneZ i ≤ 3/2 := by
  have hh : 0 < zoneTick (i+1)-zoneTick i ∧ zoneTick (i+1)-zoneTick i ≤ 4500 :=
    zone_mesh_int ⟨i,hi⟩
  have hr : 0 < (zoneTick (i+1):ℝ) - zoneTick i ∧
      (zoneTick (i+1):ℝ) - zoneTick i ≤ 4500 := by exact_mod_cast hh
  unfold zoneZ
  constructor <;> linarith only [hr.1,hr.2]

theorem zoneZ_first : zoneZ 0 = -10 := by
  rw [zoneZ,show zoneTick 0 = -30000 by decide]
  norm_num

theorem zoneZ_last : zoneZ 55 = 20 := by
  rw [zoneZ,show zoneTick 55 = 60000 by decide]
  norm_num

def ZoneMark (c : ℝ) := -10 ≤ c ∧ ∃ i : ℕ, i ≤ 55 ∧ zoneZ i = c

theorem zone_first_mark : ZoneMark (-10) := ⟨le_rfl,0,by decide,zoneZ_first⟩

end Selection
