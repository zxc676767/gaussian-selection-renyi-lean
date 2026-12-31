import Quarter11Triple
import Orbit11Station
import Orbit11Identify
import Orbit11Ranks

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap
variable {n k l m : ℕ} {α h u : ℝ} {p v : Fin n → ℝ}

theorem PriceSolution.quarter11_two (hp : PriceSolution α h p v)
    (hs : Quarter11Span (-30000000) 30000000) (ht : 1.25 ≤ α) :
    (positiveMasses p).card ≤ 2 := by
  have ha : 1 < α := by linarith
  apply hp.two_of_compact_test (by linarith)
  intro _ i j a hk hkj hji _
  have hj := hk.trans hkj
  have hki := hkj.trans hji
  exact quarter11_secant hs hp.law ht (hj.trans hji) hj hk
    (fun h => hji.ne (congrArg p h.symm)) (fun h => hki.ne (congrArg p h.symm))
    (fun h => hkj.ne (congrArg p h.symm))
    (hp.ordered ha hj hji).le (hp.ordered ha hk hkj).le (hp.ordered ha hk hki)

theorem orbit11_never_three (R : Orbit11Root k l m α h u) (ha : 1 < α)
    (H : ∀ {N : ℕ} [NeZero N] {q w : Fin N → ℝ}, PriceSolution α h q w →
      (positiveMasses q).card ≤ 2) : l = 0 := by
  by_contra! hl
  letI : NeZero (k+l+m) := ⟨by omega⟩
  let B : Orbit11Block (k+l+m) k l m := Orbit11Block.canon le_rfl
  obtain ⟨hz,hy,hx⟩ := R.shape.ordered (R.scale ha).1
  have hh := (B.levels R.shape.left R.shape.right hz hy hx).three (Nat.pos_of_ne_zero hl)
  have h2 := H (R.priced ha B)
  rw [Orbit11Block.ray,hh] at h2
  omega

end Selection
