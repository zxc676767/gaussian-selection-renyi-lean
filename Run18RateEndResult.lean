import Run18RateEndPass

/-! First nonconstant correction of the scalar tail cost on every converging nonnegative path, including those with a zero limit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem rateend18_result (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 m)) (hp : ∀ᶠ i in F, 0 ≤ g i) :
    Tendsto (fun i => (tailcost18U (b i) (g i) - tailtay18C * shiftpair18F (g i)) /
      ratescale18R (b i)) F (𝓝 (ratequant18A * ratecost18P m)) := by
  have ht := (rateend18_pass hb hg hp).add
    (((ratecost18_cont.tendsto m).comp hg).const_mul ratequant18A)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with i
  simp only [ratecost18E,Function.comp_apply,sub_add_cancel,tailcost18J]

end Selection
