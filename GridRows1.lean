import GridOmega
import GridBox

/-! Explicit dyadic witnesses checked by Lean's kernel. -/
noncomputable section
namespace Selection
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

theorem grid_step_00 : (3389/1000) ≤ tiltEnv (-2/1) := by
  apply grid_cert (b := (357012215/268435456))
    (grid_omega (x := (-2/1)) 536870912 0 536870912 2373215531 2373215534
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-2/1)-(357012215/268435456))) 893883127 0 893883127 3591396413 3591396416
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-2/1)+2*(357012215/268435456))) 177153518 177153518 0 430498371 430498374
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_01 : (3409/1000) ≤ tiltEnv (-7/4) := by
  apply grid_cert (b := (20372113/16777216))
    (grid_omega (x := (-7/4)) 469762048 0 469762048 2153747745 2153747748
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-7/4)-(20372113/16777216))) 795715856 0 795715856 3249912342 3249912345
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-7/4)+2*(20372113/16777216))) 182145568 182145568 0 421817448 421817451
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_02 : (3431/1000) ≤ tiltEnv (-3/2) := by
  apply grid_cert (b := (295477851/268435456))
    (grid_omega (x := (-3/2)) 402653184 0 402653184 1938677165 1938677168
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-3/2)-(295477851/268435456))) 698131035 0 698131035 2914735303 2914735306
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-3/2)+2*(295477851/268435456))) 188302518 188302518 0 411246473 411246476
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_03 : (1727/500) ≤ tiltEnv (-5/4) := by
  apply grid_cert (b := (265739447/268435456))
    (grid_omega (x := (-5/4)) 335544320 0 335544320 1728816626 1728816629
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-5/4)-(265739447/268435456))) 601283767 0 601283767 2587372030 2587372033
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-5/4)+2*(265739447/268435456))) 195934574 195934574 0 398351881 398351884
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_04 : (1739/500) ≤ tiltEnv (-1/1) := by
  apply grid_cert (b := (236930751/268435456))
    (grid_omega (x := (-1/1)) 268435456 0 268435456 1525135275 1525135278
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-1/1)-(236930751/268435456))) 505366207 0 505366207 2269683281 2269683284
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-1/1)+2*(236930751/268435456))) 205426046 205426046 0 382640425 382640428
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_05 : (3503/1000) ≤ tiltEnv (-3/4) := by
  apply grid_cert (b := (209282755/268435456))
    (grid_omega (x := (-3/4)) 201326592 0 201326592 1328777964 1328777967
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-3/4)-(209282755/268435456))) 410609347 0 410609347 1963920047 1963920050
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-3/4)+2*(209282755/268435456))) 217238918 217238918 0 363592291 363592294
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_06 : (3529/1000) ≤ tiltEnv (-1/2) := by
  apply grid_cert (b := (183060991/268435456))
    (grid_omega (x := (-1/2)) 134217728 0 134217728 1141077769 1141077772
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-1/2)-(183060991/268435456))) 317278719 0 317278719 1672722108 1672722111
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-1/2)+2*(183060991/268435456))) 231904254 231904254 0 340730648 340730651
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

end Selection
