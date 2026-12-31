import Triad11Slopes

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a z t : ℝ} {f d e g : ℝ → ℝ}

def triad11B (a : ℝ) (f d : ℝ → ℝ) (z t : ℝ) : ℝ :=
  (t*(z-a)*d (triad11Along a t z)-f (triad11Along a t z))/(z-a)^2

theorem triad11_B_rule (h : z ≠ a)
    (hd : HasDerivAt f (d (triad11Along a t z)) (triad11Along a t z))
    (he : HasDerivAt d (e (triad11Along a t z)) (triad11Along a t z)) :
    HasDerivAt (triad11B a f d z) (t*e (triad11Along a t z)) t := by
  have hpath := triad11_path a z t
  convert ((((hasDerivAt_id' t).mul_const (z-a)).mul (he.comp t hpath)).sub
    (hd.comp t hpath)).div_const ((z-a)^2) using 1
  have hn := sub_ne_zero.mpr h
  field_simp
  ring

def triad11A (a : ℝ) (f d e : ℝ → ℝ) (z t : ℝ) : ℝ :=
  ((t*(z-a))^2*e (triad11Along a t z)-2*(t*(z-a))*d (triad11Along a t z)
    +2*f (triad11Along a t z))/(z-a)^3

set_option maxHeartbeats 600000 in
theorem triad11_A_rule (h : z ≠ a)
    (hd : HasDerivAt f (d (triad11Along a t z)) (triad11Along a t z))
    (he : HasDerivAt d (e (triad11Along a t z)) (triad11Along a t z))
    (hg : HasDerivAt e (g (triad11Along a t z)) (triad11Along a t z)) :
    HasDerivAt (triad11A a f d e z) (t^2*g (triad11Along a t z)) t := by
  have hpath := triad11_path a z t
  have hz := (hasDerivAt_id' t).mul_const (z-a)
  convert ((((hz.pow 2).mul (hg.comp t hpath)).sub ((hz.const_mul 2).mul
    (he.comp t hpath))).add ((hd.comp t hpath).const_mul 2)).div_const ((z-a)^3) using 1
  have hn := sub_ne_zero.mpr h
  field_simp
  ring

theorem triad11_B_law (z : ℝ) (hf : f a = 0) :
    triad11B a f d z 0 = 0 ∧ triad11B a f d z 1 = triad11D a f d z := by
  have h : a+(z-a) = z := by ring
  simp [h,triad11B,triad11D,triad11Along,hf]

theorem triad11_A_law (z : ℝ) (hf : f a = 0) :
    triad11A a f d e z 0 = 0 ∧ triad11A a f d e z 1 = triad11D2 a f d e z := by
  have h : a+(z-a) = z := by ring
  simp [h,triad11A,triad11D2,triad11Along,hf]

end Selection
