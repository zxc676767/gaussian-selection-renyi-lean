import Triad11Power

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {β Λ x y p q z : ℝ}

def triad11AInv (u c : Fin n → ℝ) (β Λ x z : ℝ) :=
  backMap u c x (triad11T β Λ z)

def triad11H (u c : Fin n → ℝ) (β Λ x z : ℝ) :=
  Λ*gaussianM u c x*(triad11AInv u c β Λ x z-x-z)

def triad11G (u c : Fin n → ℝ) (β Λ x z : ℝ) :=
  let M := gaussianM u c
  let a := triad11AInv u c β Λ x z
  M x/(Λ^2*(triad11L β Λ z)^3)*triad11P β (M a) (deriv M a) (deriv (deriv M) a)

theorem triad11_inverse (hu : Law u)
    (hx : 0 < x) (hy : 0 < y) (hb : 0 < β) (hΛ : 0 < Λ)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q))))
    (hz : z ∈ Icc (-x) y) :
    let L := triad11L β Λ
    let M := gaussianM u c
    let a := triad11AInv u c β Λ x
    HasDerivAt a (1/(Λ*L z*M (a z))) z := by
  intro L M a
  obtain ⟨h1,h2⟩ := triad11_range hb hΛ hx' hy' hz
  convert (backMap_deriv hu c hx hy hl hr _ h2).comp z (triad11_TD hb hΛ h1) using 1
  change 1/(Λ*L z*M (a z)) = 1/M (a z) * (1/(Λ*L z))
  rw [one_div,one_div,one_div,mul_inv_rev]

theorem triad11_diff (hu : Law u)
    (hx : 0 < x) (hy : 0 < y) (hb : 0 < β) (hΛ : 0 < Λ)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q))))
    (hz : z ∈ Icc (-x) y) :
    let L := triad11L β Λ
    let M := gaussianM u c
    let a := triad11AInv u c β Λ x
    let d := triad11J Λ (M x) L (M ∘ a)
    let e := triad11K β Λ (M x) L (M ∘ a) (deriv M ∘ a)
    HasDerivAt (triad11H u c β Λ x) (d z) z ∧
      HasDerivAt d (e z) z ∧ HasDerivAt e (triad11G u c β Λ x z) z := by
  intro L M a d e
  have hL : 0 < L z := (triad11_range hb hΛ hx' hy' hz).1
  have hM : 0 < M (a z) := gaussianM_pos hu _ _
  have ha := triad11_inverse hu hx hy hb hΛ hl hr hx' hy' hz
  have h1 : HasDerivAt (M ∘ a) ((deriv M ∘ a) z/(Λ*L z*M (a z))) z := by
    convert (((gaussianM_smooth hu c).1 (a z)).hasDerivAt.comp z ha) using 1
    rw [mul_one_div]
    rfl
  have h2 : HasDerivAt (deriv M ∘ a) (deriv (deriv M) (a z)/(Λ*L z*M (a z))) z := by
    convert (((gaussianM_smooth hu c).2 (a z)).hasDerivAt.comp z ha) using 1
    rw [mul_one_div]
  refine ⟨?_,triad11_derivJ (M x) hΛ hL hM (triad11_LD _ _ _) h1,
    triad11_derivK (M x) hΛ hL hM (triad11_LD _ _ _) h1 h2⟩
  convert (((ha.sub_const x).sub (hasDerivAt_id' z)).const_mul (Λ*M x)) using 1
  change M x/(L z*M (a z))-Λ*M x = Λ*M x*(1/(Λ*L z*M (a z))-1)
  field_simp
  ring

end Selection
