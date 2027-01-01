import D17Integral
import Gauss15Pack

noncomputable section
open Complex
namespace Selection

def d17Opp (a b : ℂ) := d17G (-a) (b-a) * d17G (-b) (a-b)
def d17K (a b : ℂ) := d17Opp a b * d17G a b

def d17V (t : ℝ) (a b : ℂ) := (t:ℂ)*d17K a b*gauss15U (t-1) a b

def d17Pack (t : ℝ) (p : ℂ × ℂ) : Disk12Data :=
  let x := p.1
  let y := p.2
  ⟨![gauss15U t x (x+y),gauss15U t (-x) y,gauss15U t (-(x+y)) (-y)],
   ![d17Opp x (x+y),d17Opp (-x) y,d17Opp (-(x+y)) (-y)],
   ![d17V t x (x+y),d17V t (-x) y,d17V t (-(x+y)) (-y)]⟩

theorem d17_opp_swap (a b : ℂ) : d17Opp a b = d17Opp b a := mul_comm _ _

theorem d17_k_swap (a b : ℂ) : d17K a b = d17K b a := by
  rw [d17K,d17K,d17_opp_swap,d17_cswap a b]

theorem d17_v_swap (t : ℝ) (a b : ℂ) : d17V t a b = d17V t b a := by
  rw [d17V,d17V,gauss15_u_swap,d17_k_swap]

theorem d17_v_mul (t : ℝ) {a b : ℂ} (hs : Gauss15Safe a b) :
    gauss15P a b*d17V t a b = (t:ℂ)*d17K a b*gauss15U t a b := by
  rw [←gauss15_exp hs,d17V,gauss15U,gauss15U,mul_left_comm,←exp_add,ofReal_sub,ofReal_one]
  congr 2
  ring

end Selection