import Triad11Flow

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {a B : ℝ → ℝ} {z : ℝ}

theorem triad11_transport (hp : Law u) (c : Fin n → ℝ)
    (ha : HasDerivAt a (1/(B z*gaussianM u c (a z))) z) :
    let J := gaussianJ u c
    let M := gaussianM u c ∘ a
    let Q := triad11Q J ∘ a
    let R := triad11R J ∘ a
    let U := triad11U J ∘ a
    let V := triad11V J ∘ a
    HasDerivAt M ((1-Q z)*M z/B z) z ∧
    HasDerivAt Q (triad11AQ (Q z) (R z)/B z) z ∧
    HasDerivAt R (triad11BR (Q z) (R z) (U z)/B z) z ∧
    HasDerivAt U (triad11C (Q z) (U z) (V z)/B z) z := by
  intro J M Q R U V
  have hm := gaussianM_pos hp c (a z)
  refine ⟨?_,?_,?_,?_⟩
  · convert (((gaussianM_smooth hp c).1 (a z)).hasDerivAt.comp z ha) using 1
    rw [(triad11_normM hp c _).1]
    dsimp only [M,Q,J,Function.comp_apply]
    rw [mul_one_div,div_mul_eq_div_div,div_right_comm]
    congr 1
    field_simp
    ring
  · convert ((triad11_jet hp c 1 (gaussianJ_thrice hp c (-(a z)))).comp z ha) using 1
    rw [mul_one_div,div_mul_eq_div_div,div_right_comm,mul_div_cancel_left₀ _ hm.ne']
    norm_num [triad11AQ,Q,R,J,triad11Q,triad11R,triad11J3]
  · have hd := (triad11_fourth hp c (-(a z))).2.differentiableAt
    convert ((triad11_jet hp c 2 hd).comp z ha) using 1
    rw [mul_one_div,div_mul_eq_div_div,div_right_comm,mul_div_cancel_left₀ _ hm.ne']
    norm_num [triad11BR,Q,R,U,J,triad11R,triad11U,triad11J4]
  · have hd := (triad11_fifth hp c (-(a z))).2.differentiableAt
    convert ((triad11_jet hp c 3 hd).comp z ha) using 1
    rw [mul_one_div,div_mul_eq_div_div,div_right_comm,mul_div_cancel_left₀ _ hm.ne']
    norm_num [triad11C,Q,U,V,J,triad11U,triad11V,triad11J5]

theorem triad11_scaled (hp : Law u) (c : Fin n → ℝ) (β Λ x : ℝ) (hΛ : 0 < Λ) :
    let J := gaussianJ u c
    let a := triad11AInv u c β Λ x
    let M := gaussianM u c ∘ a
    let B := fun t => Λ*triad11L β Λ t
    let S := Λ*gaussianM u c x
    triad11G u c β Λ x = fun t => triad11Factor 3 S B M t*
      triad11P3 β (triad11Q J (a t)) (triad11R J (a t)) := by
  intro J a M B S
  funext t
  unfold triad11G
  dsimp only
  rw [triad11_normP hp]
  unfold triad11Factor S B M J a
  simp only [Function.comp_apply,mul_pow]
  rw [show Λ^3 = Λ*Λ^2 by ring, mul_assoc Λ,mul_assoc Λ,
    mul_div_mul_left _ _ hΛ.ne']
  ring

end Selection
