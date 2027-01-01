import Phase15Base

noncomputable section
open Real
namespace Selection

theorem phase15_equalize {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∃ w : ℝ, exp (w/2)*A = exp (-(w/2))*B := by
  let w := log B-log A
  refine ⟨w,?_⟩
  have hs : exp w*A = B := by rw [exp_sub,exp_log hb,exp_log ha,div_mul_cancel₀ _ ha.ne']
  calc
    _ = exp (-(w/2))*(exp w*A) := by
      rw [←mul_assoc,←exp_add,show -(w/2)+w=w/2 by ring]
    _ = _ := by rw [hs]

theorem phase15_balance {F : ℂ → ℂ} {p A B : ℝ} (hg : Phase15Good F)
    (h0 : F 0 = p) (h1 : F (1/2) = A) (h2 : F (-(1/2)) = B)
    (hp : 0 < p) (ha : 0 < A) (hb : 0 < B) (hle : A*B ≤ (1.2*p)^2) :
    p/12 < ‖F Complex.I‖ := by
  obtain ⟨w,hw⟩ := phase15_equalize ha hb
  have he : exp (w/2)*A ≤ 1.2*p := by
    have hx : (exp (w/2)*A)^2 = A*B := by
      rw [pow_two]
      calc
        _ = (exp (w/2)*A)*(exp (-(w/2))*B) := congrArg ((exp (w/2)*A) * ·) hw
        _ = A*B := by rw [exp_neg]; field_simp; ring
    nlinarith
  have hi : phase15W w (1/2) = (exp (w/2):ℂ) := by
    rw [phase15W,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_ofNat,mul_one_div]
  have hj : phase15W w (-(1/2)) = (exp (-(w/2)):ℂ) := by
    rw [phase15W,mul_neg,mul_one_div,Complex.ofReal_exp,Complex.ofReal_neg,
      Complex.ofReal_div,Complex.ofReal_ofNat]
  have h := hg w
  rw [h0,h1,h2,hi,hj,←Complex.ofReal_mul,←Complex.ofReal_mul,
    Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re,←hw] at h
  have hn : (phase15W w Complex.I * F Complex.I).re ≤ ‖F Complex.I‖ := by
    refine (show _ ≤ ‖phase15W w Complex.I * F Complex.I‖ from
      Complex.re_le_abs _).trans_eq ?_
    rw [norm_mul,phase15W,Complex.norm_exp_ofReal_mul_I,one_mul]
  linarith only [hp,h,hn,he]

theorem phase15_exp {x : ℝ} (h : x < 1.15^2/2) : exp (x/4) ≤ 1.2 := by
  have he := add_one_le_exp (-(x/4))
  rw [exp_neg,←one_div,le_div_iff₀ (exp_pos _)] at he
  nlinarith [exp_pos (x/4)]

end Selection