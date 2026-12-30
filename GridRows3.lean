import GridOmega
import GridBox

/-! Explicit dyadic witnesses checked by Lean's kernel. -/
noncomputable section
namespace Selection
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

theorem grid_step_14 : (741/200) ≤ tiltEnv (3/2) := by
  apply grid_cert (b := (49610477/268435456))
    (grid_omega (x := (3/2)) 402653184 402653184 0 138789749 138789752
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((3/2)-(49610477/268435456))) 353042707 353042707 0 185475294 185475297
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((3/2)+2*(49610477/268435456))) 501874138 501874138 0 71687438 71687441
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_15 : (1859/500) ≤ tiltEnv (7/4) := by
  apply grid_cert (b := (42418175/268435456))
    (grid_omega (x := (7/4)) 469762048 469762048 0 89877744 89877747
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((7/4)-(42418175/268435456))) 427343873 427343873 0 118976054 118976057
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((7/4)+2*(42418175/268435456))) 554598398 554598398 0 48142206 48142209
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_16 : (3729/1000) ≤ tiltEnv (2/1) := by
  apply grid_cert (b := (36634381/268435456))
    (grid_omega (x := (2/1)) 536870912 536870912 0 55247861 55247864
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((2/1)-(36634381/268435456))) 500236531 500236531 0 72540326 72540329
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((2/1)+2*(36634381/268435456))) 610139674 610139674 0 30485563 30485566
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_17 : (1869/500) ≤ tiltEnv (9/4) := by
  apply grid_cert (b := (31993869/268435456))
    (grid_omega (x := (9/4)) 603979776 603979776 0 32132453 32132456
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((9/4)-(31993869/268435456))) 571985907 571985907 0 41901612 41901615
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((9/4)+2*(31993869/268435456))) 667967514 667967514 0 18160592 18160595
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_18 : (749/200) ≤ tiltEnv (5/2) := by
  apply grid_cert (b := (28263275/268435456))
    (grid_omega (x := (5/2)) 671088640 671088640 0 17637824 17637827
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((5/2)-(28263275/268435456))) 642825365 642825365 0 22870493 22870496
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((5/2)+2*(28263275/268435456))) 727615190 727615190 0 10161078 10161081
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_19 : (3751/1000) ≤ tiltEnv (11/4) := by
  apply grid_cert (b := (12623341/134217728))
    (grid_omega (x := (11/4)) 738197504 738197504 0 9120739 9120742
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((11/4)-(12623341/134217728))) 712950822 712950822 0 11772270 11772273
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((11/4)+2*(12623341/134217728))) 788690868 788690868 0 5334771 5334774
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

theorem grid_step_20 : (751/200) ≤ tiltEnv (3/1) := by
  apply grid_cert (b := (22785503/268435456))
    (grid_omega (x := (3/1)) 805306368 805306368 0 4437838 4437841
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((3/1)-(22785503/268435456))) 782520865 782520865 0 5706701 5706704
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
    (grid_omega (x := ((3/1)+2*(22785503/268435456))) 850877374 850877374 0 2627081 2627084
      (by rw [abs_le];constructor <;> norm_num) (by norm_num [gridD]) (by norm_num [gridD]) (by decide))
  all_goals norm_num

end Selection
