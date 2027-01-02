import Run18TailTaylorRelative

/-! The weighted error tends to zero for sublinear perturbations,
even when they grow without bound in either direction. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t : ℝ}


variable {g a c : ι → ℝ} {M v : ℝ}

theorem tailtay18_weights (x : ℝ) :
    |x/(1+x^2)| ≤ 1 ∧ |x^2/(1+x^2)| ≤ 1 := by
  have hp : 0 < 1+x^2 := by positivity
  rw [abs_div,abs_div,abs_of_pos hp,abs_of_nonneg (sq_nonneg x)]
  constructor
  · rw [div_le_iff₀ hp,one_mul,abs_le]
    constructor <;> nlinarith only [sq_nonneg (x+1),sq_nonneg (x-1),sq_nonneg x]
  rw [div_le_iff₀ hp,one_mul]
  linarith

theorem tailtay18_weighted (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto (fun i => g i / centerlaw18K (b i)) F (𝓝 0)) :
    Tendsto (fun i => (tailtay18T (b i) (g i) - (g i)^2 * tailtay18C)/(1+(g i)^2))
      F (𝓝 0) := by
  obtain ⟨q,hq,he⟩ := tailtay18_path hb hg
  have ht := hq.sub_const tailtay18C
  rw [sub_self] at ht
  have hl : ∀ᶠ i in F, |g i/(1+(g i)^2)| ≤ 1 :=
    Eventually.of_forall fun i => (tailtay18_weights _).1
  have hu : ∀ᶠ i in F, |(g i)^2/(1+(g i)^2)| ≤ 1 :=
    Eventually.of_forall fun i => (tailtay18_weights _).2
  have ha := (tailtay18_mul_zero hl (centererr18_slope hb)).add (tailtay18_mul_zero hu ht)
  rw [add_zero] at ha
  apply ha.congr'
  filter_upwards [he] with i hi
  rw [hi,tailtay18A]
  ring

end Selection
