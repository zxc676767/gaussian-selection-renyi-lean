import Gap8Tests
import Gap8Sharp
import LocalCutArea

/-! A direct analytical short-gap estimate at large score. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {x z m : ℝ}

def gap8Objective (p v : Fin n → ℝ) (x m t : ℝ) :=
  m*gap8Third p v x t + (-3*m^2+4)*millsQ t + (3*m^3-8*m+3*m)*millsL t +
    (-m^4+4*m^2-3*m^2+9/4)

theorem gap8_objective_value (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    let m := gaussianM p v x
    let c := deriv (gaussianM p v) x
    let d := deriv (deriv (gaussianM p v)) x
    Gap8Value p v x (gap8Objective p v x m) (m*d-4*c+9/4) := by
  intro m c d
  have h := ((((gap8_value_third hp v x).scale m).add
    ((gap8_value_quad hp v x).scale (-3*m^2+4))).add
    ((gap8_value_ell hp v x).scale (3*m^3-8*m+3*m))).add
    (gap8_value hp v x (-m^4+4*m^2-3*m^2+9/4))
  convert h using 1
  unfold m c d
  ring

theorem gap8_objective_bound (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (he : m = gaussianM p v x) (hm : 256 ≤ m) (hy : 5/4 ≤ m-x) :
    Gap8Bound p v x (gap8Objective p v x m) := by
  obtain ⟨z,hz0,hz⟩ := gap8_mode ht hx
  have hd := gap8_distance_one hp ht hx hz
  rw [← he] at hd
  have hm' : 64 ≤ m := by linarith only [hm]
  have hm0 : 0 ≤ m := by linarith only [hm]
  have hle := gap8_mode_value hz0 hm' hy hd
  have hs := gap8_square hv hz hle hm' hd
  have hq := gap8_fourth hv hz hle hm' hd
  have hh := gap8_distance hp ht hx (show 0 ≤ m/4 by positivity) hs
  rw [← he] at hh
  have hl := (localCut_mode_bound hp v x z hz.symm.le).trans_eq he.symm
  have hb := ((gap8_q_bound p v x).scale hm0).add
    (hs.add (hq.scale (show (0:ℝ) ≤ 8 by norm_num)))
  apply hb.mono
  intro t
  dsimp only [gap8Objective,gap8Third,millsQ]
  rw [gap8_sharp_algebra]
  exact add_le_add le_rfl (gap8_sharp_scalar hm hl (show m*(m-millsL z)^2 ≤ 4 by linarith only [hh]) t)

theorem gap8_high (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hm : 256 ≤ gaussianM p v x) (hy : 5/4 ≤ gaussianM p v x-x) :
    gaussianM p v x * deriv (deriv (gaussianM p v)) x + 1/4 ≤ 2*(deriv (gaussianM p v) x)^2 := by
  have h := (gap8_objective_bound hp hv ht hx rfl hm hy).value hp ht hx (gap8_objective_value hp v x)
  linarith only [h,sq_nonneg (deriv (gaussianM p v) x-1)]

end Selection
