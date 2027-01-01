import Shift15Order

noncomputable section
open Real Set
namespace Selection

theorem shift15_square {A B P R x y : ℝ} (u v : ℝ) (h1 : A*B ≤ 2*R*P)
    (h2 : (-x/2*A+R)*P ≤ A*(A+B)) (h3 : (-y/2*B+R)*P ≤ B*(B+A)) :
    (u*(-(x*u)/2*A+(2*v-u)*R)+v*(-(y*v)/2*B+(2*u-v)*R))*P -
      (u*A+v*B)*(u*A+v*B) ≤ 0 := by
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (u-v)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg u),mul_le_mul_of_nonneg_left h3 (sq_nonneg v)]

def shift15N (x y u v : ℝ) := u*tri8Weight x y + v*tri8Weight y x
def shift15D (a b u v t : ℝ) := shift15N (a+u*t) (b+v*t) u v / tri8Prob (a+u*t) (b+v*t)

theorem shift15_deriv (a b u v t : ℝ) :
    ∃ d, HasDerivAt (shift15D a b u v) d t ∧ d ≤ 0 := by
  have hp := shift15_p a b u v t
  have h1 := (shift15_e a b u v t).const_mul u
  have h2 := (shift15_e b a v u t).const_mul v
  refine ⟨_,(h1.add h2).div hp (shift15_positive _ _).ne',?_⟩
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  let x := a+u*t
  let y := b+v*t
  have h3 := shift15_row y x
  rw [shift15_r_swap y x,shift15_symm y x] at h3
  rw [shift15_r_swap (b+v*t) (a+u*t)]
  exact shift15_square u v (shift15_cross x y) (shift15_row x y) h3

theorem shift15_decrease (a b u v : ℝ) : Antitone (shift15D a b u v) := by
  apply antitone_of_deriv_nonpos (fun t => (shift15_deriv a b u v t).choose_spec.1.differentiableAt)
  intro t
  rw [(shift15_deriv a b u v t).choose_spec.1.deriv]
  exact (shift15_deriv a b u v t).choose_spec.2

def shift15Log (a b u v t : ℝ) := Real.log (tri8Prob (a+u*t) (b+v*t))

theorem shift15_log (a b u v t : ℝ) :
    HasDerivAt (shift15Log a b u v) (shift15D a b u v t) t :=
  (shift15_p a b u v t).log (shift15_positive _ _).ne'

theorem shift15_midpoint (a b u v : ℝ) :
    tri8Prob (a+u/2) (b+v/2)*tri8Prob (a-u/2) (b-v/2) ≤ tri8Prob a b ^ 2 := by
  let L := shift15Log a b u v
  let D := shift15D a b u v
  let H := fun t => L t + L (-t)
  have hd (t : ℝ) : HasDerivAt H (D t + D (-t)*(-1)) t :=
    (shift15_log a b u v t).add ((shift15_log a b u v (-t)).comp t (hasDerivAt_id' t).neg)
  have hm : AntitoneOn H (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    intro t ht
    have hh : 0 ≤ t := (show t ∈ Ici (0:ℝ) from interior_subset ht)
    have h : D t ≤ D (-t) := shift15_decrease a b u v (by linarith)
    rw [(hd t).deriv]
    linarith only [h]
  have hl := hm (left_mem_Ici : (0:ℝ) ∈ Ici 0) (show (1/2:ℝ) ∈ Ici 0 by norm_num)
    (by norm_num)
  rw [← log_le_log_iff (mul_pos (shift15_positive _ _) (shift15_positive _ _))
    (pow_pos (shift15_positive _ _) 2),log_mul (shift15_positive _ _).ne' (shift15_positive _ _).ne',
    pow_two,log_mul (shift15_positive _ _).ne' (shift15_positive _ _).ne']
  simpa only [H,L,shift15Log,mul_neg,mul_one_div,←sub_eq_add_neg,neg_zero,mul_zero,add_zero,sub_zero] using hl

end Selection