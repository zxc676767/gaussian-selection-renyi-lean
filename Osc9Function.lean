import Tail9Three
import Osc9Valley
noncomputable section
open Real Set
namespace Selection

def osc9F (a b c x : ℝ) :=
  wr9R x + a + b*millsL x + c*millsQ x

theorem osc9_function (a b c : ℝ) (hc : c ≤ 0)
    {t x y z : ℝ} (htx : t < x) (hxy : x < y) (hyz : y < z)
    (hx : osc9F a b c x < osc9F a b c t) :
    osc9F a b c y < max (osc9F a b c x) (osc9F a b c z) := by
  let f := fun t => wr9R t + a + b*millsL t + c*millsQ t
  let g := fun t => wr9U t + b + c*millsSlope t
  let k := fun t => wr9P t + c
  have hf (t : ℝ) : HasDerivAt f (g t * millsV t) t := by
    convert (((wr9_R_diff t).add_const a).add
      ((millsL_deriv t).const_mul b)).add ((millsQ_deriv t).const_mul c) using 1
    unfold g
    ring
  let B := fun t => millsB t/(millsV t)^2
  have hg (t : ℝ) : HasDerivAt g (k t * B t) t := by
    convert ((wr9_U_diff t).add_const b).add ((millsSlope_deriv t).const_mul c) using 1
    unfold k B
    ring
  have hk : Cross9Up k := by
    intro u v huv hu
    unfold k at hu ⊢
    have hi := tail9_increasing huv (by linarith only [hu,hc])
    linarith only [hu,hi]
  exact osc9_valley hf millsV_pos hg
    (fun u => div_pos (millsB_pos u) (sq_pos_of_pos (millsV_pos u))) hk htx hxy hyz hx

theorem osc9_coordinate (m q d l x : ℝ) :
    tail9Variation m q d l (millsL x) =
      osc9F (-d-m*q+l*m) (q+2*q^2/m^2-l) (m-4*q/m) x := by
  rw [tail9Variation,millsCoordinateR_eq,millsCoordinateQ,millsX_l,osc9F]
  ring

theorem osc9_variation {m q : ℝ} (hm : 0 < m) (hq : m^2 ≤ 4*q)
    (d l : ℝ) {t x y z : ℝ} (htx : t < x) (hxy : x < y) (hyz : y < z)
    (hx : tail9Variation m q d l (millsL x) < tail9Variation m q d l (millsL t)) :
    tail9Variation m q d l (millsL y) <
      max (tail9Variation m q d l (millsL x)) (tail9Variation m q d l (millsL z)) := by
  simp only [osc9_coordinate] at hx ⊢
  exact osc9_function _ _ _ (sub_nonpos.mpr ((le_div_iff₀ hm).mpr (by rwa [← sq]))) htx hxy hyz hx

end Selection
