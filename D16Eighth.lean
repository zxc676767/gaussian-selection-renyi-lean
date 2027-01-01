import D16Polynomial

noncomputable section
open Real Set
namespace Selection

def d16Both (a b c A B C x y u v w : ℝ) :=
  0 < d16Poly a b c A B C x y u v w 1 ∧
  0 < d16Poly a b c A B C x y (u^2) (v^2) (w^2) 2

/-- Only three positive eighth roots are needed for both checks.
An implementation can supply interval bounds on the roots independently. -/
def D16Witness (x y : ℝ) :=
  let a := min12A x y
  let b := min12B x y
  let c := min12C x y
  let g := deriv (triad11Integral x y)
  ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u^8 = a ∧ v^8 = b ∧ w^8 = c ∧
    d16Both a b c (g 0) (g (-x)) (g (-(x+y))) x y u v w

variable {x y : ℝ}

theorem d16_both (hx : 0 < x) (hy : 0 < y) :
    D16Witness x y ↔ 0 < d16Kernel x y (1/8) ∧ 0 < d16Kernel x y (1/4) := by
  obtain ⟨hc,hcb,hba,_⟩ := min12_ordered hx hy
  have hb := hc.trans hcb
  have ha := hb.trans hba
  have he (a : ℝ) (h : 0 < a) : (a^((1:ℝ)/8))^8 = a := by
    rw [←Real.rpow_mul_natCast h.le,show (1:ℝ)/8*(8:ℕ) = 1 by norm_num,Real.rpow_one]
  have he' (a : ℝ) (h : 0 < a) : (a^((1:ℝ)/8))^2 = a^((1:ℝ)/4) := by
    rw [←Real.rpow_mul_natCast h.le,show (1:ℝ)/8*(2:ℕ) = 1/4 by norm_num]
  dsimp only [D16Witness,d16Kernel]
  rw [d16_poly_sign ha hb hc hx hy,d16_poly_sign ha hb hc hx hy,
    show (8:ℝ)*(1/8) = 1 by norm_num,show (8:ℝ)*(1/4) = 2 by norm_num]
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,h1,h2,h3,hp⟩
    rw [d16Both,d16_power_eighth ha hu h1,d16_power_eighth hb hv h2,
      d16_power_eighth hc hw h3,he' _ ha,he' _ hb,he' _ hc] at hp
    exact hp
  intro hp
  refine ⟨_,_,_,rpow_pos_of_pos ha _,rpow_pos_of_pos hb _,rpow_pos_of_pos hc _,
    he _ ha,he _ hb,he _ hc,?_⟩
  rw [d16Both,he' _ ha,he' _ hb,he' _ hc]
  exact hp

theorem d16_eighth_iff (hx : 0 < x) (hy : 0 < y) :
    (∀ t ∈ Icc (1/8:ℝ) (1/4), 0 < d16Kernel x y t) ↔ D16Witness x y :=
  (d16_two_checks hx hy (by norm_num) (by norm_num) (by norm_num)).trans
    (d16_both hx hy).symm

end Selection