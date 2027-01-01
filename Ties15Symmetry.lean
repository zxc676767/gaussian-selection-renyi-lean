import Disk12Hessian
import Mathlib.Tactic

noncomputable section
namespace Selection

def Disk12Data.relabeled (a : Disk12Data) (i j k : Fin 3) : Disk12Data :=
  ⟨![a.u i,a.u j,a.u k],![a.g i,a.g j,a.g k],![a.d i,a.d j,a.d k]⟩

set_option maxHeartbeats 1500000

theorem ties15_swap (x y : ℂ) (a : Disk12Data) :
    disk12HN (-x) (y+x) (a.relabeled 1 0 2) = -disk12HN x y a := by
  unfold disk12HN disk12HT disk12B disk12C disk12W
  simp [Disk12Data.relabeled]
  ring

theorem ties15_cycle (x y : ℂ) (a : Disk12Data) :
    disk12HN y (-(x+y)) (a.relabeled 1 2 0) = disk12HN x y a := by
  unfold disk12HN disk12HT disk12B disk12C disk12W
  simp [Disk12Data.relabeled]
  ring

theorem ties15_flip (x y : ℂ) (a : Disk12Data) :
    disk12HN (x+y) (-y) (a.relabeled 0 2 1) = -disk12HN x y a := by
  unfold disk12HN disk12HT disk12B disk12C disk12W
  simp [Disk12Data.relabeled]
  ring

end Selection
