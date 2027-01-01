import D17Pack
import Ties15Hessian

noncomputable section
namespace Selection

theorem d17_swap (t : ℝ) (x y : ℂ) :
    d17Pack t (-x,x+y) = (d17Pack t (x,y)).relabeled 1 0 2 := by
  simp [d17Pack,Disk12Data.relabeled,gauss15_u_swap t (-y) (-y+ -x),
    d17_opp_swap (-y) (-y+ -x),d17_v_swap t (-y) (-y+ -x)]

theorem d17_cycle (t : ℝ) (x y : ℂ) :
    d17Pack t (y,-(x+y)) = (d17Pack t (x,y)).relabeled 1 2 0 := by
  have h : y+ -(x+y) = -x := by ring
  simp [d17Pack,Disk12Data.relabeled,h,gauss15_u_swap t y (-x),d17_opp_swap y (-x),
    d17_v_swap t y (-x),gauss15_u_swap t (-y) (-y+ -x),d17_opp_swap (-y) (-y+ -x),
    d17_v_swap t (-y) (-y+ -x)]

theorem d17_flip (t : ℝ) (x y : ℂ) :
    d17Pack t (x+y,-y) = (d17Pack t (x,y)).relabeled 0 2 1 := by
  have h : x+y+ -y = x := by ring
  simp [d17Pack,Disk12Data.relabeled,h,gauss15_u_swap t (x+y) x,
    d17_opp_swap (x+y) x,d17_v_swap t (x+y) x]

def d17Arc (t : ℝ) (b z : ℂ) := d17Pack t (line15 (0,b) split15X z)

theorem d17_arc (t : ℝ) (b z : ℂ) : d17Arc t b z = d17Pack t (z,b-z/2) := by
  unfold d17Arc
  congr 1
  ext1 <;> simp [line15,split15X]
  ring

theorem d17_reflect (t : ℝ) (b z : ℂ) :
    d17Arc t b (-z) = (d17Arc t b z).relabeled 1 0 2 := by
  rw [d17_arc,d17_arc,←d17_swap,show b- -z/2=z+(b-z/2) by ring]

theorem d17_arc_y (t : ℝ) (b z : ℂ) :
    (d17Pack t (line15 (b,0) split15Y z)).relabeled 1 2 0 = d17Arc t (-b) z := by
  rw [d17_arc,←d17_cycle]
  congr 1
  ext1 <;> simp [line15,split15Y]
  ring

theorem d17_arc_z (t : ℝ) (b z : ℂ) :
    (d17Pack t (line15 (b,-b) split15Z z)).relabeled 0 2 1 = d17Arc t b z := by
  rw [d17_arc,←d17_flip]
  congr 1
  ext1 <;> simp [line15,split15Z] <;> ring

end Selection