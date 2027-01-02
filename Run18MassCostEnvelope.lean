import Run18MassCostKernel

/-! The exact envelope derivative follows from contact with a supporting price at every signed offset. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ} {f w : ℝ → ℝ}

theorem masscost18_support (m : ℕ) (x y : ℝ) :
    twinray18W 1 m y + masscost18F m y * x ≤ twinray18W 1 m x + masscost18F m x * x := by
  letI : NeZero (1+0+m) := ⟨by omega⟩
  let B : Orbit11Block (1+0+m) 1 0 m := Orbit11Block.canon (le_refl _)
  have he := B.twinsecant18_dual zero_lt_one x y
  rw [masscost18_kernel]
  have hs (t : ℝ) : (m:ℝ) * orbit11C 1 0 m (1/2) t = 1 - orbit11A 1 0 m (1/2) t := by
    have ht := twinsecant18_total zero_lt_one m t
    rw [Nat.cast_one,one_mul] at ht
    linarith only [ht]
  rw [hs x,hs y] at he
  linarith only [he]

theorem masscost18_deriv (hm : 0 < m) (x : ℝ) :
    HasDerivAt (fun y => twinray18W 1 m y + masscost18F m y * y) (masscost18F m x) x := by
  have hw := (twinray18_result zero_lt_one hm x).differentiableAt.hasDerivAt
  have hf := (masscost18_regular m x).differentiableAt.hasDerivAt
  have ht : IsLocalMax (fun y => twinray18W 1 m y + masscost18F m y * x) x :=
    Filter.Eventually.of_forall (masscost18_support m x)
  have he := ht.hasDerivAt_eq_zero (hw.add (hf.mul_const x))
  simpa only [Pi.add_def,Pi.mul_def,id_eq,mul_one,← add_assoc,he,zero_add] using
    hw.add (hf.mul (hasDerivAt_id' x))

end Selection
