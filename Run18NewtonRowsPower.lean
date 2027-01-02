import Run18SignRowsSigned
import Run18RootMomentPower

/-! The integral giving a row power sum has no list of stationary angles as an argument. Inactive rows contribute zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open Classical in
def newtonrows18Power (upper : Bool) (n k l m : ℕ) (α h : ℝ) (j : ℕ) :=
  if Orbit11Strip upper n k l m h then
    rootmoment18 k l m α h fun w => (orbit11Signed upper w)^j
  else 0

theorem newtonrows18_power (ha : 1 < α) (upper : Bool) (n k l m : ℕ) (h : ℝ) (j : ℕ) :
    newtonrows18Power upper n k l m α h j =
      ∑ I ∈ rootfull18Row upper n k l m α h, (signrows18Score upper α h I)^j := by
  classical
  by_cases hs : Orbit11Strip upper n k l m h
  · rw [newtonrows18Power,if_pos hs,rootmoment18_power ha hs,
      rootfull18Row,dif_pos hs,Finset.sum_image]
    · rfl
    exact fun _ _ _ _ he => congrArg Orbit11Index.u he
  simp [newtonrows18Power,rootfull18Row,hs]

theorem newtonrows18_size (ha : 1 < α) (upper : Bool) (n k l m : ℕ) (h : ℝ) :
    ⌊newtonrows18Power upper n k l m α h 0⌋₊ = (rootfull18Row upper n k l m α h).card := by
  rw [newtonrows18_power ha]
  simp

end Selection
