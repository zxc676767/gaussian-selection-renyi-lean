import Triad11Narrow
import Triad11SwapFirst
import Triad11SwapPair
import Triad11Matrix

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b c u v w k : ℝ}

/-- Uniform in the common shift. The price gap of a selected pair may be
decreased by any amount. The two positive semidefinite conditions use
the exact scale loss, including near equality of the two triples. -/
def Triad11Transfer (k : ℝ) (J P : ℝ → ℝ) (s : ℝ) : Prop :=
  let f := deriv (deriv J) s-k*deriv (deriv P) s
  let d := triad11J3 J s-k*triad11J3 P s
  let e := triad11J4 J s-k*triad11J4 P s
  let g := triad11J5 J s-k*triad11J5 P s
  J s ∈ Icc (k*P s) (P s) ∧
  deriv J s ∈ Icc (k*deriv P s) (deriv P s) ∧
  Triad11Matrix (1-k) f d e ∧ Triad11Matrix ((1-k)/3) d e g ∧
  12*e^2 ≤ (1-k)^2 ∧ |g| ≤ 1-k

set_option maxHeartbeats 600000 in
theorem Triad11Swap.transfer (h : Triad11Swap a b c u v w k) (s : ℝ) :
    Triad11Transfer k (triad11Sym a b c) (triad11Sym u v c) s := by
  let J := triad11Sym a b c
  let P := triad11Sym u v c
  have hD (t) : HasDerivAt (fun x => deriv (deriv J) x-k*deriv (deriv P) x)
      (triad11J3 J t-k*triad11J3 P t) t :=
    ((gaussianJ_thrice triad11N ![a,b,c] t).hasDerivAt).sub
      ((gaussianJ_thrice triad11N ![u,v,c] t).hasDerivAt.const_mul k)
  have hd (t) : HasDerivAt (fun x => triad11J3 J x-k*triad11J3 P x)
      (triad11J4 J t-k*triad11J4 P t) t :=
    ((triad11_fourth triad11N ![a,b,c] t).2.differentiableAt.hasDerivAt).sub
      ((triad11_fourth triad11N ![u,v,c] t).2.differentiableAt.hasDerivAt.const_mul k)
  have he (t) : HasDerivAt (fun x => triad11J4 J x-k*triad11J4 P x)
      (triad11J5 J t-k*triad11J5 P t) t :=
    ((triad11_fifth triad11N ![a,b,c] t).2.differentiableAt.hasDerivAt).sub
      ((triad11_fifth triad11N ![u,v,c] t).2.differentiableAt.hasDerivAt.const_mul k)
  unfold Triad11Transfer
  intro f d e g
  have h1 : Triad11Matrix ((1-k)*1) f d e := h.second.matrix hD hd s
  have h2 : Triad11Matrix ((1-k)*(1/3)) d e g := h.third.matrix hd he s
  rw [mul_one] at h1
  rw [show (1-k)*(1/3) = (1-k)/3 by ring] at h2
  obtain ⟨hm,hn⟩ := h.first s
  exact ⟨hm,hn,h1,h2,by linear_combination 3 * h2.bounds.2.1,by linarith only [h2.bounds.2.2]⟩

/-- With the centre of the pair fixed, use its squared half-width
as the grid coordinate. The multiplier is the exponential of the
difference of the two grid coordinates. -/
theorem triad11_squared_gap {p r d : ℝ} (hr : 0 ≤ r) (hd : r ≤ d) (s : ℝ) :
    Triad11Transfer (exp (r^2-d^2)) (triad11Sym (p+d) (p-d) (-2*p))
      (triad11Sym (p+r) (p-r) (-2*p)) s := by
  have hw : ∃ w ∈ Icc (0:ℝ) 1, (2*w-1)*d = r := by
    rcases lt_or_eq_of_le (hr.trans hd) with hp|hp
    · refine ⟨(1+r/d)/2,⟨by positivity,?_⟩,?_⟩
      · linarith only [(div_le_one hp).mpr hd]
      field_simp
      ring
    exact ⟨0,⟨le_rfl,by norm_num⟩,by linarith only [hp,hr,hd]⟩
  obtain ⟨w,hw,he⟩ := hw
  have hg := triad11_swap (show p+d+(p-d)+ -2*p = 0 by ring) hw
  rw [show w*(p+d)+(1-w)*(p-d) = p+r by linarith only [he],
    show w*(p-d)+(1-w)*(p+d) = p-r by linarith only [he],
    show -(w*(1-w)*(p+d-(p-d))^2) = r^2-d^2 by rw [← he];ring] at hg
  exact hg.transfer s

theorem Triad11Transfer.translate {J P : ℝ → ℝ} {m s : ℝ}
    (h : Triad11Transfer k J P (m+s)) :
    Triad11Transfer k (fun t => J (m+t)) (fun t => P (m+t)) s := by
  have hD (F : ℝ → ℝ) : deriv (fun z => F (m+z)) = fun z => deriv F (m+z) :=
    funext (deriv_comp_const_add F m)
  simpa only [Triad11Transfer,triad11J5,triad11J4,triad11J3,hD] using h

/-- A continuous comparison between two slices of the actual kernel,
with no restriction on the second price gap or the evaluation point. -/
theorem triad11_integral_transfer {x y z : ℝ} (hz : 0 ≤ z) (hx : z ≤ x) (s : ℝ) :
    Triad11Transfer (exp ((z^2-x^2)/4)) (triad11Integral x y)
      (fun t => triad11Integral z (y+(x-z)/2) ((x-z)/2+t)) s := by
  let p := (x+2*y)/6
  have h (X : ℝ) :
      triad11Integral X (y+(x-X)/2) =
        fun t => triad11Sym (p+X/2) (p-X/2) (-2*p) (p+X/2+t) := by
    rw [triad11_recenter (x := X) (y := y+(x-X)/2) (m := p+X/2) (by unfold p;ring)]
    rw [show p+X/2-X = p-X/2 by ring,
      show p+X/2-(X+(y+(x-X)/2)) = -2*p by unfold p;ring]
  have h0 := h x
  rw [sub_self,zero_div,add_zero] at h0
  have he : (fun t => triad11Integral z (y+(x-z)/2) ((x-z)/2+t)) =
      (fun t => triad11Sym (p+z/2) (p-z/2) (-2*p) (p+x/2+t)) := by
    funext t
    rw [h z]
    change triad11Sym (p+z/2) (p-z/2) (-2*p) (p+z/2+((x-z)/2+t)) = _
    rw [show p+z/2+((x-z)/2+t) = p+x/2+t by ring]
  rw [h0,he,show (z^2-x^2)/4 = (z/2)^2-(x/2)^2 by ring]
  exact Triad11Transfer.translate
    (triad11_squared_gap (p := p) (r := z/2) (d := x/2)
      (by linarith only [hz]) (by linarith only [hx]) (p+x/2+s))

end Selection
