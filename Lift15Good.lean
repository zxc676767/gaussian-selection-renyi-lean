import Lift15Identity
import Phase15Cdf
import Gauss15Compare

noncomputable section
open Complex MeasureTheory
namespace Selection

theorem lift15_weighted (q r s a b : ℝ) : Phase15Good
    (fun z => phase15Bias r z * phase15Bias s z * lift15J q r s a b z) := by
  let G := fun t z => (phase15Bias r z * phase15Bias s z)*lift15Kernel q r s a b t z
  have hg (t : ℝ) : Phase15Good (G t) := by
    have hh := phase15_density_good (phase15_cdf_good
      (phase15_cdf_good phase15_one s (t+b)) r (t+a)) q t
    have he : G t = fun z => phase15Density q t z *
        (phase15Cdf r (t+a) z*(phase15Cdf s (t+b) z*1)) := by
      funext z
      unfold G lift15Kernel phase15Cdf lift15Arg phase15Shift
      ring
    rw [he]
    exact hh
  have hi (z : ℂ) : Integrable (fun t => G t z) :=
    (lift15_int q r s a b z).const_mul _
  have h := phase15_integral hg hi
  simpa only [G,integral_mul_left,lift15J] using h

def mid15F (a b u v c : ℝ) (z : ℂ) :=
  exp ((c:ℂ)*z^2) * gauss15P ((a:ℂ)+u*z) ((b:ℂ)+v*z)

theorem lift15_good (q r s a b : ℝ) :
    Phase15Good (mid15F a b (q-r) (q-s) ((q^2+r^2+s^2)/2)) := by
  have he : (fun z => phase15Bias r z * phase15Bias s z * lift15J q r s a b z) =
      mid15F a b (q-r) (q-s) ((q^2+r^2+s^2)/2) := by
    funext z
    rw [lift15_identity,←mul_assoc]
    unfold mid15F lift15Pair phase15Bias phase15Shift
    rw [←exp_add,←exp_add]
    push_cast
    congr 2
    ring
  rw [←he]
  exact lift15_weighted q r s a b

theorem mid15_good (a b : ℂ) :
    Phase15Good (mid15F a.re b.re a.im b.im (gauss15Charge a b)) := by
  let q := (a.im+b.im)/3
  have hc : (q^2+(q-a.im)^2+(q-b.im)^2)/2 = gauss15Charge a b := by
    unfold q gauss15Charge
    ring
  simpa only [sub_sub_cancel,hc] using lift15_good q (q-a.im) (q-b.im) a.re b.re

end Selection