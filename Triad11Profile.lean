import Triad11Inverse

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {β Λ x y p q z : ℝ}

theorem triad11_obstruction (hu : Law u)
    (hx : 0 < x) (hy : 0 < y) (hb : 0 < β) (hΛ : 0 < Λ)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q))))
    (h : let M := gaussianM u c
      exp ((1-β)*q)*(M x*exp (β*q)/M (x+y)-Λ*M x) +
      (y/x)^2*exp (-((1-β)*p))*(M x*exp (β*(-p))/M 0-Λ*M x) ≤
      (1+y/x)^2*(Λ*M x-1)) :
    Triad11Tilt x y (exp (-((1-β)*p))) (exp ((1-β)*q)) (triad11G u c β Λ x) := by
  let M := gaussianM u c
  let L := triad11L β Λ
  let a := triad11AInv u c β Λ x
  let d := triad11J Λ (M x) L (M ∘ a)
  let e := triad11K β Λ (M x) L (M ∘ a) (deriv M ∘ a)
  have H := triad11_end_T hb hΛ hx' hy'
  have ha : a (-x) = 0 := by
    unfold a triad11AInv
    rw [H.1]
    exact backMap_at hu c x _ _ (by
      rw [logGap_zero _ (gaussianJ_pos hu c 0),hl,neg_add_cancel])
  have hb' : a 0 = x := by
    unfold a triad11AInv
    rw [H.2.1]
    exact backMap_at hu c x _ _ (by rw [zero_add])
  have hc : a y = x+y := by
    unfold a triad11AInv
    rw [H.2.2]
    exact backMap_at hu c x _ _ (by linarith only [hr])
  have hD (z : ℝ) (hz : z ∈ Icc (-x) y) :=
    triad11_diff hu hx hy hb hΛ hl hr hx' hy' hz
  apply triad11_contraction (f := triad11H u c β Λ x) (d := d) (e := e) hx hy
    (fun z hz => (hD z hz).1) (fun z hz => (hD z hz).2.1) (fun z hz => (hD z hz).2.2)
  · change Λ*M x*(a (-x)-x- -x) = 0
    rw [ha]
    ring
  · change Λ*M x*(a 0-x-0) = 0
    rw [hb']
    ring
  · change Λ*M x*(a y-x-y) = 0
    rw [hc]
    ring
  obtain ⟨hL,hR⟩ := triad11_end_L hΛ hx' hy'
  have hdL : d (-x) = M x*exp (β*(-p))/M 0-Λ*M x := by
    change M x/(triad11L β Λ (-x)*M (a (-x)))-Λ*M x = _
    rw [ha,hL,mul_neg,exp_neg,div_mul_eq_div_div,div_eq_mul_inv (M x)]
  have hdR : d y = M x*exp (β*q)/M (x+y)-Λ*M x := by
    change M x/(triad11L β Λ y*M (a y))-Λ*M x = _
    rw [hc,hR,exp_neg,div_mul_eq_div_div,div_inv_eq_mul]
  have hd0 : -d 0 = Λ*M x-1 := by
    change -(M x/(triad11L β Λ 0*M (a 0))-Λ*M x) = _
    rw [hb',show triad11L β Λ 0 = 1 by simp [triad11L],one_mul,
      div_self (gaussianM_pos hu c x).ne',neg_sub]
  rw [hd0,hdL,hdR]
  exact h

end Selection
