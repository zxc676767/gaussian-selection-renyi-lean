import Triad11Factors
import Triad11PairBounds
import Triad11Compare
import Triad11Origin

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b c s : ℝ}

theorem triad11_Dderiv (s : ℝ) : HasDerivAt sharp10D (sharp10E s) s :=
  (sharp10D_diff s).hasDerivAt

theorem triad11_Ederiv (s : ℝ) : HasDerivAt sharp10E (deriv sharp10E s) s :=
  (triad11_E_diff s).hasDerivAt

theorem triad11_center_pair : Triad11Pair sharp10D (1/3) :=
  (triad11_third_pair (show (0:ℝ)+0+0 = 0 by norm_num)).1

theorem triad11_centered_estimates (hz : a+b+c = 0) (hs : |s| ≤ 0.02) :
    let k := triad11Scale a b c
    let J := triad11Sym a b c
    J s ∈ Icc (k*sharp9P s) (sharp9P s) ∧
    deriv J s ∈ Icc (k*sharp10B s) (sharp10B s) ∧
    deriv (deriv J) s-k*sharp10C s ∈ Icc 0 ((1-k)*1) ∧
    triad11J3 J s-k*sharp10D s ∈ Icc 0 ((1-k)*(1/3)) ∧
    |triad11J4 J s-k*sharp10E s| ≤ 4*((1-k)*(1/3)) ∧
    |triad11J5 J s-k*deriv sharp10E s| ≤ 4*((1-k)*(1/3)) := by
  intro k J
  obtain ⟨h1,h2⟩ := triad11_first_transfer hz s
  have hd (t) : HasDerivAt (fun x => triad11J3 J x-k*sharp10D x)
      (triad11J4 J t-k*sharp10E t) t :=
    ((triad11_fourth triad11N ![a,b,c] t).2.differentiableAt.hasDerivAt).sub
      ((triad11_Dderiv t).const_mul k)
  have he (t) : HasDerivAt (fun x => triad11J4 J x-k*sharp10E x)
      (triad11J5 J t-k*deriv sharp10E t) t :=
    ((triad11_fifth triad11N ![a,b,c] t).2.differentiableAt.hasDerivAt).sub
      ((triad11_Ederiv t).const_mul k)
  have hf := (triad11_third_pair hz).2
  exact ⟨h1,h2,(triad11_second_pair hz).2.val s,hf.val s,hf.errors hd he hs⟩

theorem triad11_scale_bound (hr : a^2+b^2+c^2 ≤ 0.000024) :
    triad11Scale a b c ∈ Icc 0.999988 1 := by
  unfold triad11Scale
  exact ⟨by linarith only [hr,add_one_le_exp (-(a^2+b^2+c^2)/2)],
    exp_le_one_iff.mpr (by linarith only [sq_nonneg a,sq_nonneg b,sq_nonneg c])⟩

end Selection
