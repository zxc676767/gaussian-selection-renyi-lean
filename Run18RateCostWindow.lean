import Run18RateCostBase

/-! For scaled probabilities between u squared and any fixed upper bound the log coordinate stays in the twice-logarithmic window. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratecost18_window (hb : Tendsto b F (𝓝[>] 0))
    (hg : ∀ᶠ i in F, g i ∈ Icc ((b i)^2) m) :
    ∀ᶠ i in F, |-log (g i)| ≤ 2*ratescale18L (b i) := by
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (ratescale18_top hb).eventually (eventually_ge_atTop (log m / 2)),hg] with i hi hl h
  have hp : 0 < b i := hi
  have h1 := Real.log_le_log (pow_pos hp 2) h.1
  have h2 := Real.log_le_log ((pow_pos hp 2).trans_le h.1) h.2
  rw [Real.log_pow,Nat.cast_ofNat] at h1
  have he : log (b i) = -ratescale18L (b i) := by rw [ratescale18L,one_div,log_inv,neg_neg]
  rw [he] at h1
  rw [abs_neg,abs_le]
  constructor
  · linarith only [h1]
  linarith only [hl,h2]

theorem ratecost18_abs (x : ℝ) :
    |x / (x^2+1)| ≤ 1 ∧ |x^2 / (x^2+1)| ≤ 1 := by
  have h : 0 < x^2+1 := by positivity
  simp only [abs_div,abs_of_pos h,div_le_one h,abs_of_nonneg (sq_nonneg x)]
  exact ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1)],by nlinarith [sq_nonneg (x-1)]⟩,
    le_add_of_nonneg_right zero_le_one⟩

end Selection
