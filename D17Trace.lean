import D17Real
import D17Pack
import D16Kernel

noncomputable section
open Complex
namespace Selection

theorem d17_profile (x y : ℝ) :
    deriv (triad11Integral x y) 0 = d17g x (x+y) ∧
    deriv (triad11Integral x y) (-x) = d17g (-x) y ∧
    deriv (triad11Integral x y) (-(x+y)) = d17g (-(x+y)) (-y) := by
  let v : Fin 3 → ℝ := ![0,-x,-(x+y)]
  have he : gaussianJ triadLaw v = triad11Integral x y := by
    funext z
    unfold gaussianJ gaussianK triad11Integral
    rw [tri8_support tri8_card (tri8_pos 0) (tri8_pos 1) (tri8_pos 2)
      (by decide) (by decide) (by decide)]
    simp only [Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton,
      show (0:Fin 3) ≠ 1 by decide,show (0:Fin 3) ≠ 2 by decide,
      show (1:Fin 3) ≠ 2 by decide,or_self,not_false_eq_true,Finset.prod_singleton,
      show v 0 = 0 from rfl,show v 1 = -x from rfl,show v 2 = -(x+y) from rfl,
      sub_zero,sub_neg_eq_add]
  rw [←he]
  refine ⟨?_,?_,?_⟩
  · have h := d17_deriv v (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
    change deriv (gaussianJ triadLaw v) 0 = d17g (0- -x) (0- -(x+y)) at h
    simpa only [zero_sub,neg_neg] using h
  · have h := d17_deriv v (i:=1) (j:=0) (k:=2) (by decide) (by decide) (by decide)
    change deriv (gaussianJ triadLaw v) (-x) = d17g (-x-0) (-x- -(x+y)) at h
    rwa [sub_zero,show -x- -(x+y)=y by ring] at h
  have h := d17_deriv v (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide)
  change deriv (gaussianJ triadLaw v) (-(x+y)) = d17g (-(x+y)-0) (-(x+y)- -x) at h
  rwa [sub_zero,show -(x+y)- -x= -y by ring] at h

def d17Trace (x y t : ℝ) : Disk12Data :=
  let a := min12A x y
  let b := min12B x y
  let c := min12C x y
  let g := deriv (triad11Integral x y)
  let A := g 0
  let B := g (-x)
  let C := g (-(x+y))
  let k := t * (A*B*C)
  ⟨![(a^t:ℝ),(b^t:ℝ),(c^t:ℝ)],![(B*C:ℝ),(A*C:ℝ),(A*B:ℝ)],
    ![(k*a^(t-1):ℝ),(k*b^(t-1):ℝ),(k*c^(t-1):ℝ)]⟩

set_option maxHeartbeats 600000 in
theorem d17_trace (x y t : ℝ) : d17Pack t (x,y) = d17Trace x y t := by
  obtain ⟨h₁,h₂,h₃⟩ := d17_profile x y
  have ha (u v : ℂ) : d17Opp u (u+v) = d17G (-u) v * d17G (-(u+v)) (-v) := by
    rw [d17Opp,add_sub_cancel_left,show u-(u+v)= -v by ring]
  have hb (u v : ℂ) : d17Opp (-u) v = d17G u (u+v)*d17G (-(u+v)) (-v) := by
    rw [d17Opp,neg_neg,show v- -u=u+v by ring,show -u-v= -(u+v) by ring,
      d17_cswap (-v)]
  have hc (u v : ℂ) : d17Opp (-(u+v)) (-v) = d17G u (u+v)*d17G (-u) v := by
    rw [d17Opp,neg_neg,neg_neg,show -v- -(u+v)=u by ring,
      show -(u+v)- -v= -u by ring,d17_cswap (u+v),d17_cswap v]
  simp only [d17Pack,d17Trace,min12A,min12B,min12C,d17V,d17K,ha,hc,h₁,h₂,h₃]
  simp only [hb]
  simp only [←ofReal_add,←ofReal_neg,gauss15_u_real,d17_g_real,ofReal_mul]
  congr 1
  funext i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> ring

end Selection