import Wr9Rolle
import Wr9Critical
import Cross9Step

/-! The second derivative ratio has derivative of sign F0.
Three successive applications of Rolle give the four-zero bound. -/
noncomputable section
open Real Set
namespace Selection

def millsCoordinateR (u : ℝ) :=
  -deriv (deriv (deriv gaussianOmega)) (millsX u) / gaussianOmega (millsX u)

theorem millsCoordinateR_eq (x : ℝ) :
    millsCoordinateR (millsL x) = wr9R x := by
  rw [millsCoordinateR,millsX_l,wr9_R_formula]

theorem wr9_zero_count (hh : Cross9Up wr9F0) (a b c : ℝ) :
    {u : ℝ | 0 < u ∧ millsCoordinateR u + a + b*u + c*millsCoordinateQ u = 0}.encard ≤ 4 := by
  by_contra! h
  obtain ⟨u,hu,hz⟩ := wr9_select h
  let x := fun i => millsX (u i)
  have he i : millsL (x i) = u i := millsL_x (hz i).1
  have hx : StrictMono x := by
    intro i j hij
    apply millsL_strict.lt_iff_lt.mp
    rw [he,he]
    exact hu hij
  let f := fun t => wr9R t + a + b*millsL t + c*millsQ t
  let g := fun t => wr9U t + b + c*millsSlope t
  let k := fun t => wr9P t + c
  have hf (t : ℝ) : HasDerivAt f (g t * millsV t) t := by
    convert (((wr9_R_diff t).add_const a).add
      ((millsL_deriv t).const_mul b)).add ((millsQ_deriv t).const_mul c) using 1
    unfold g
    ring
  have hfx (i : Fin 5) : f (x i) = 0 := by
    unfold f
    rw [← millsCoordinateR_eq,he]
    exact (hz i).2
  obtain ⟨y,hy,hy'⟩ := wr9_rolle (n := 4) hf millsV_pos x hx hfx
  let B := fun t => millsB t/(millsV t)^2
  have hg (t : ℝ) : HasDerivAt g (k t * B t) t := by
    convert ((wr9_U_diff t).add_const b).add ((millsSlope_deriv t).const_mul c) using 1
    unfold k B
    ring
  obtain ⟨z,hz1,hz2⟩ := wr9_rolle (n := 3) hg
    (fun t => div_pos (millsB_pos t) (sq_pos_of_pos (millsV_pos t))) y hy hy'
  let C := fun t => millsV t / ((millsL t)^2 * (millsB t)^2)
  have hk (t : ℝ) : HasDerivAt k (wr9F0 t * C t) t := by
    convert (wr9_p_diff t).add_const c using 1
    unfold C
    ring
  obtain ⟨w,hw,hw'⟩ := wr9_rolle (n := 2) hk (fun t => div_pos (millsV_pos t)
    (mul_pos (sq_pos_of_pos (millsL_pos t)) (sq_pos_of_pos (millsB_pos t)))) z hz1 hz2
  exact (hh (hw (show (0:Fin 2) < 1 by decide)) (hw' 0).ge).ne (hw' 1).symm

end Selection
