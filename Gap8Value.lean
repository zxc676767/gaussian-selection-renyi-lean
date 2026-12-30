import Gap8Growth

/-! Linear combinations of integrable moments. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


def Gap8Value {n : ℕ} (p v : Fin n → ℝ) (x : ℝ) (f : ℝ → ℝ) (u : ℝ) : Prop :=
  Integrable (fun t => nearDensity p v x t * f t) ∧
    (∫ t, nearDensity p v x t * f t) = u

variable {n : ℕ} {p v : Fin n → ℝ} {x : ℝ} {f g : ℝ → ℝ} {a b : ℝ}

theorem Gap8Value.add (hf : Gap8Value p v x f a) (hg : Gap8Value p v x g b) :
    Gap8Value p v x (fun t => f t+g t) (a+b) := by
  unfold Gap8Value
  simp only [mul_add]
  exact ⟨hf.1.add'' hg.1,by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩

theorem Gap8Value.scale (hf : Gap8Value p v x f a) (b : ℝ) :
    Gap8Value p v x (fun t => b*f t) (b*a) := by
  have he : (fun t => nearDensity p v x t * (b*f t)) =
      fun t => b * (nearDensity p v x t * f t) := by ext t;ring
  unfold Gap8Value
  rw [he]
  exact ⟨hf.1.const_mul b,by rw [integral_mul_left,hf.2]⟩

theorem gap8_value (hp : Law p) (v : Fin n → ℝ) (x a : ℝ) :
    Gap8Value p v x (fun _ => a) a := by
  obtain ⟨hi,he⟩ := near_mass hp v x
  exact ⟨hi.mul_const a,by rw [integral_mul_right,he,one_mul]⟩

theorem gap8_value_ell (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    Gap8Value p v x millsL (gaussianM p v x) := near_first hp v x

theorem gap8_value_quad (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    Gap8Value p v x millsQ ((gaussianM p v x)^2-deriv (gaussianM p v) x) := by
  rw [nearSecond_eq hp,sub_sub_cancel]
  exact near_second hp v x

def gap8Third (p v : Fin n → ℝ) (x t : ℝ) :=
  gaussianReverseSum p v (t-x) * millsQ t

theorem gap8_value_third (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    Gap8Value p v x (gap8Third p v x)
      (deriv (deriv (gaussianM p v)) x - 3 * gaussianM p v x * deriv (gaussianM p v) x +
        (gaussianM p v x)^3) := by
  let H := fun t => nearRK p v t * (gaussianOmega (t- -x) * millsQ (t- -x))
  have he : (fun t => nearDensity p v x t * gap8Third p v x t) =
      fun t => H (t+ -x) / gaussianJ p v (-x) := by
    ext t
    unfold H nearDensity gap8Third nearRK
    rw [add_sub_cancel_right,← sub_eq_add_neg]
    ring
  obtain ⟨hi,hd⟩ := momentZone_second (nearRK_kernel hp v) (-x)
  unfold Gap8Value
  rw [he]
  refine ⟨(hi.comp_add_right (-x)).div_const _,?_⟩
  rw [integral_div, integral_add_right_eq_self H,gaussianM_second_formula hp,
    nearRK_identity hp,hd.deriv]
  unfold H
  ring

end Selection
