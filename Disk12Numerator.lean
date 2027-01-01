import Disk12Product
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

noncomputable section
namespace Selection
open Complex

/-- The entries u are the three powered masses and d the three price derivatives
of the powers. The g entries are derivatives of the unpowered common profile. -/
structure Disk12Data where
  u : Fin 3 → ℂ
  g : Fin 3 → ℂ
  d : Fin 3 → ℂ

def Disk12Data.bounded (a : Disk12Data) : Prop :=
  (∀ i, ‖a.u i‖ ≤ 1.3) ∧ (∀ i, ‖a.g i‖ ≤ 25) ∧ ∀ i, ‖a.d i‖ ≤ 215

def disk12C (x y : ℂ) (a : Disk12Data) := y*a.u 0 - (x+y)*a.u 1 + x*a.u 2
def disk12W (x y : ℂ) := x*y*(x+y)
def disk12B (x y : ℂ) (a : Disk12Data) := (a.u 0-a.u 1) * y * (x+y)
def disk12T (x y : ℂ) (a : Disk12Data) (u h : ℂ) (i j k : Fin 3) :=
  h^2 * (disk12B x y a + disk12C x y a * u - disk12W x y * a.d i) * a.g j * a.g k
def disk12N (x y : ℂ) (a : Disk12Data) :=
  disk12T x y a x y 0 1 2 + disk12T x y a (-x) (-(x+y)) 1 0 2 +
  disk12T x y a (-(2*y+x)) x 2 0 1

variable {x y : ℂ} {a : Disk12Data}

theorem disk12_c_bound (hx : ‖x‖ ≤ 6) (hy : ‖y‖ ≤ 6) (ha : a.bounded) :
    ‖disk12C x y a‖ ≤ 31.2 := by
  have he : ‖x+y‖ ≤ 12 := by linarith only [norm_add_le x y,hx,hy]
  have hu := ha.1
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul,norm_mul,norm_mul]
  apply le_trans (b := (6*1.3 + 12*1.3 + 6*1.3 : ℝ))
  · gcongr <;> apply hu
  · norm_num

theorem disk12_w_bound (hx : ‖x‖ ≤ 6) (hy : ‖y‖ ≤ 6) : ‖disk12W x y‖ ≤ 432 := by
  have he : ‖x+y‖ ≤ 12 := by linarith only [norm_add_le x y,hx,hy]
  rw [disk12W,norm_mul,norm_mul]
  apply le_trans (b := (6*6*12 : ℝ))
  · gcongr
  · norm_num

theorem disk12_b_bound (hx : ‖x‖ ≤ 6) (hy : ‖y‖ ≤ 6) (ha : a.bounded) :
    ‖disk12B x y a‖ ≤ 187.2 := by
  have he : ‖x+y‖ ≤ 12 := by linarith only [norm_add_le x y,hx,hy]
  have hp : ‖a.u 0-a.u 1‖ ≤ 2.6 := by
    linarith only [norm_sub_le (a.u 0) (a.u 1),ha.1 0,ha.1 1]
  rw [disk12B,norm_mul,norm_mul]
  apply le_trans (b := (2.6*6*12 : ℝ))
  · gcongr
  · norm_num

theorem disk12_t_bound (hx : ‖x‖ ≤ 6) (hy : ‖y‖ ≤ 6) (ha : a.bounded)
    {u h : ℂ} (hu : ‖u‖ ≤ 18) (hh : ‖h‖ ≤ 12) (i j k : Fin 3) :
    ‖disk12T x y a u h i j k‖ ≤ 9000000000 := by
  have hm : ‖disk12B x y a + disk12C x y a * u - disk12W x y * a.d i‖ ≤ 100000 := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul,norm_mul]
    have hw := disk12_w_bound hx hy
    have hc := disk12_c_bound hx hy ha
    have hb := disk12_b_bound hx hy ha
    have hd := ha.2.2 i
    apply le_trans (b := (187.2 + 31.2*18 + 432*215 : ℝ))
    · gcongr
    · norm_num
  rw [disk12T,norm_mul,norm_mul,norm_mul,norm_pow]
  have hj := ha.2.1 j
  have hk := ha.2.1 k
  apply le_trans (b := (12^2*100000*25*25 : ℝ))
  · gcongr
  · norm_num

theorem disk12_n_bound (hx : ‖x‖ ≤ 6) (hy : ‖y‖ ≤ 6) (ha : a.bounded) :
    ‖disk12N x y a‖ ≤ 27000000000 := by
  have he : ‖x+y‖ ≤ 12 := by linarith only [norm_add_le x y,hx,hy]
  have hz : ‖-(2*y+x)‖ ≤ 18 := by
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_ofNat]
    linarith only [hx,hy]
  have hx' : ‖x‖ ≤ 18 := by linarith
  have hy' : ‖y‖ ≤ 12 := by linarith
  have a0 := disk12_t_bound hx hy ha hx' hy' 0 1 2
  have a1 := disk12_t_bound hx hy ha (show ‖-x‖ ≤ 18 by rwa [norm_neg])
    (show ‖-(x+y)‖ ≤ 12 by rwa [norm_neg]) 1 0 2
  have a2 := disk12_t_bound hx hy ha hz (show ‖x‖ ≤ 12 by linarith) 2 0 1
  unfold disk12N
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith only [a0,a1,a2]

end Selection
