import Gauss15Branch
import Ties15Real

noncomputable section
open Complex
namespace Selection

def gauss15G (a b : ℂ) := gauss15Edge (b-a) (-a)

def gauss15K (a b : ℂ) :=
  let e := gauss15Edge a b
  let f := gauss15Edge b a
  let g := gauss15G a b
  e*f+f*g+g*e

def gauss15V (t : ℝ) (a b : ℂ) := (t:ℂ)*gauss15K a b*gauss15U (t-1) a b

def gauss15Pack (t : ℝ) (p : ℂ × ℂ) : Disk12Data :=
  let x := p.1
  let y := p.2
  ⟨![gauss15U t x (x+y),gauss15U t (-x) y,gauss15U t (-(x+y)) (-y)],
   ![gauss15G x (x+y),gauss15G (-x) y,gauss15G (-(x+y)) (-y)],
   ![gauss15V t x (x+y),gauss15V t (-x) y,gauss15V t (-(x+y)) (-y)]⟩

theorem gauss15_edge_flip (a b : ℂ) :
    gauss15Edge (-a) (b-a) = gauss15Edge a b := by
  unfold gauss15Edge
  rw [neg_sq,show 2*(b-a)- -a = 2*b-a by ring]

theorem gauss15_g_swap (a b : ℂ) : gauss15G a b = gauss15G b a := by
  unfold gauss15G
  rw [←gauss15_edge_flip,neg_sub,show -a-(b-a) = -b by ring]

theorem gauss15_u_swap (t : ℝ) (a b : ℂ) : gauss15U t a b = gauss15U t b a := by
  rw [gauss15U,gauss15U,gauss15_log_swap]

theorem gauss15_k_swap (a b : ℂ) : gauss15K a b = gauss15K b a := by
  simp only [gauss15K,gauss15_g_swap a b]
  ring

theorem gauss15_v_swap (t : ℝ) (a b : ℂ) : gauss15V t a b = gauss15V t b a := by
  rw [gauss15V,gauss15V,gauss15_u_swap,gauss15_k_swap]

theorem gauss15_k_move (a b : ℂ) : gauss15K (-a) (b-a) = gauss15K a b := by
  simp only [gauss15K,gauss15G,gauss15_edge_flip]
  rw [show b-a- -a = b by ring,neg_neg]
  ring

theorem gauss15_v_mul (t : ℝ) {a b : ℂ} (hs : Gauss15Safe a b) :
    gauss15P a b*gauss15V t a b = (t:ℂ)*gauss15K a b*gauss15U t a b := by
  rw [←gauss15_exp hs,gauss15V,gauss15U,gauss15U,mul_left_comm,←exp_add,ofReal_sub,ofReal_one]
  congr 2
  ring

theorem gauss15_a (x y : ℂ) :
    gauss15G x (x+y) = gauss15Edge (-y) (-(x+y)) := by
  rw [gauss15_g_swap,gauss15G,show x-(x+y) = -y by ring]

theorem gauss15_b (x y : ℂ) :
    gauss15G (-x) y = gauss15Edge (x+y) x := by
  rw [gauss15G,neg_neg,show y- -x = x+y by ring]

theorem gauss15_c (x y : ℂ) :
    gauss15G (-(x+y)) (-y) = gauss15Edge x (x+y) := by
  rw [gauss15G,neg_neg,show -y- -(x+y) = x by ring]

theorem gauss15_k_real (x y : ℝ) :
    gauss15K x ((x:ℂ)+y) = (min12Det (min12X x y) (min12Y x y) (min12Z x y):ℂ) := by
  unfold gauss15K
  dsimp only
  rw [gauss15_a]
  simp only [min12Det,min12X,min12Y,min12Z,ofReal_add,ofReal_mul,ofReal_neg,←gauss15_edge_real]
  ring

set_option maxHeartbeats 550000 in
theorem gauss15_trace (x y t : ℝ) : gauss15Pack t (x,y) = trace15 x y t := by
  have hb : gauss15K (-(x:ℂ)) y = gauss15K x ((x:ℂ)+y) := by
    simpa only [add_sub_cancel_left] using gauss15_k_move x ((x:ℂ)+y)
  have hc : gauss15K (-((x:ℂ)+y)) (-y) = gauss15K x ((x:ℂ)+y) := by
    rw [gauss15_k_swap (x:ℂ)]
    simpa only [show (x:ℂ)-(x+y) = -y by ring] using gauss15_k_move ((x:ℂ)+y) x
  simp only [gauss15Pack,trace15,min12A,min12B,min12C,gauss15V,gauss15_a,gauss15_b,gauss15_c,
    hb,hc,gauss15_k_real]
  simp only [←ofReal_add,←ofReal_neg,gauss15_u_real,gauss15_edge_real,ofReal_mul]
  rw [show x+y+ -y=x by ring]
  rfl

end Selection