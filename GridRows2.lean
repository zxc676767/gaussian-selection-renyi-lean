import GridOmega
import GridBox

/-! Explicit dyadic witnesses checked by Lean's kernel. -/
noncomputable section
namespace Selection
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

theorem grid_step_07 : (711/200) ≤ tiltEnv (-1/4) := by
  apply grid_cert (b := (79275785/134217728))
    (grid_omega (x := (-1/4)) 67108864 0 67108864 963553978 963553981
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-1/4)-(79275785/134217728))) 225660434 0 225660434 1399051270 1399051273
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((-1/4)+2*(79275785/134217728))) 249994276 249994276 0 313737640 313737643
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_08 : (3581/1000) ≤ tiltEnv (0/1) := by
  apply grid_cert (b := (136035317/268435456))
    (grid_omega (x := (0/1)) 0 0 0 797884559 797884562
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((0/1)-(136035317/268435456))) 136035317 0 136035317 1146034644 1146034647
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((0/1)+2*(136035317/268435456))) 272070634 272070634 0 282612262 282612265
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_09 : (1803/500) ≤ tiltEnv (1/4) := by
  apply grid_cert (b := (3617245/8388608))
    (grid_omega (x := (1/4)) 67108864 67108864 0 645839370 645839373
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((1/4)-(3617245/8388608))) 48642976 0 48642976 916711571 916711574
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((1/4)+2*(3617245/8388608))) 298612544 298612544 0 247837088 247837091
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_10 : (363/100) ≤ tiltEnv (1/2) := by
  apply grid_cert (b := (97861237/268435456))
    (grid_omega (x := (1/2)) 134217728 134217728 0 509160432 509160435
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((1/2)-(97861237/268435456))) 36356491 36356491 0 713708719 713708722
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((1/2)+2*(97861237/268435456))) 329940202 329940202 0 210488626 210488629
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_11 : (913/250) ≤ tiltEnv (3/4) := by
  apply grid_cert (b := (82415415/268435456))
    (grid_omega (x := (3/4)) 201326592 201326592 0 389382055 389382058
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((3/4)-(82415415/268435456))) 118911177 118911177 0 538897182 538897185
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((3/4)+2*(82415415/268435456))) 366157422 366157422 0 172214087 172214090
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_12 : (459/125) ≤ tiltEnv (1/1) := by
  apply grid_cert (b := (17337329/67108864))
    (grid_omega (x := (1/1)) 268435456 268435456 0 287599969 287599972
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((1/1)-(17337329/67108864))) 199086140 199086140 0 393095004 393095007
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((1/1)+2*(17337329/67108864))) 407134088 407134088 0 135029946 135029949
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_13 : (369/100) ≤ tiltEnv (5/4) := by
  apply grid_cert (b := (3655921/16777216))
    (grid_omega (x := (5/4)) 335544320 335544320 0 204225457 204225460
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((5/4)-(3655921/16777216))) 277049584 277049584 0 275868810 275868813
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((5/4)+2*(3655921/16777216))) 452533792 452533792 0 100970199 100970202
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

end Selection
