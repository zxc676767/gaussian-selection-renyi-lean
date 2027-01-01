import Gauss15Pack
import Ties15Hessian

noncomputable section
namespace Selection

theorem gauss15_swap (t : ℝ) (x y : ℂ) :
    gauss15Pack t (-x,x+y) = (gauss15Pack t (x,y)).relabeled 1 0 2 := by
  simp [gauss15Pack,Disk12Data.relabeled,gauss15_u_swap t (-y) (-y+ -x),
    gauss15_g_swap (-y) (-y+ -x),gauss15_v_swap t (-y) (-y+ -x)]

theorem gauss15_cycle (t : ℝ) (x y : ℂ) :
    gauss15Pack t (y,-(x+y)) = (gauss15Pack t (x,y)).relabeled 1 2 0 := by
  have h : y+ -(x+y) = -x := by ring
  simp [gauss15Pack,Disk12Data.relabeled,h,gauss15_u_swap t y (-x),gauss15_g_swap y (-x),
    gauss15_v_swap t y (-x),gauss15_u_swap t (-y) (-y+ -x),gauss15_g_swap (-y) (-y+ -x),
    gauss15_v_swap t (-y) (-y+ -x)]

theorem gauss15_flip (t : ℝ) (x y : ℂ) :
    gauss15Pack t (x+y,-y) = (gauss15Pack t (x,y)).relabeled 0 2 1 := by
  have h : x+y+ -y = x := by ring
  simp [gauss15Pack,Disk12Data.relabeled,h,gauss15_u_swap t (x+y) x,
    gauss15_g_swap (x+y) x,gauss15_v_swap t (x+y) x]

def gauss15Arc (t : ℝ) (b z : ℂ) := gauss15Pack t (line15 (0,b) split15X z)

theorem gauss15_arc (t : ℝ) (b z : ℂ) : gauss15Arc t b z = gauss15Pack t (z,b-z/2) := by
  unfold gauss15Arc
  congr 1
  ext1 <;> simp [line15,split15X]
  ring

theorem gauss15_reflect (t : ℝ) (b z : ℂ) :
    gauss15Arc t b (-z) = (gauss15Arc t b z).relabeled 1 0 2 := by
  rw [gauss15_arc,gauss15_arc,←gauss15_swap,show b- -z/2=z+(b-z/2) by ring]

theorem gauss15_arc_y (t : ℝ) (b z : ℂ) :
    (gauss15Pack t (line15 (b,0) split15Y z)).relabeled 1 2 0 = gauss15Arc t (-b) z := by
  rw [gauss15_arc,←gauss15_cycle]
  congr 1
  ext1 <;> simp [line15,split15Y]
  ring

theorem gauss15_arc_z (t : ℝ) (b z : ℂ) :
    (gauss15Pack t (line15 (b,-b) split15Z z)).relabeled 0 2 1 = gauss15Arc t b z := by
  rw [gauss15_arc,←gauss15_flip]
  congr 1
  ext1 <;> simp [line15,split15Z] <;> ring

end Selection