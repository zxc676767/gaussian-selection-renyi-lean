import Run18TailTaylorError
import Run18TailTaylorWeighted

/-! Logarithmic coordinates for positive limiting mass, compact
intervals away from zero and sublinear logarithmic deviations. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t : ℝ}


variable {g a c : ι → ℝ} {M v : ℝ}

theorem tailtay18_log (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 v)) (hv : 0 < v) :
    Tendsto (fun i => tailtay18T (b i) (-log (g i))) F (𝓝 ((log v)^2 * tailtay18C)) := by
  simpa only [neg_sq] using tailtay18_limit hb (hg.log hv.ne').neg

theorem tailtay18_compact (hb : Tendsto b F (𝓝[>] 0))
    (hx : 0 < x) (hg : ∀ᶠ i in F, g i ∈ Icc x M) :
    Tendsto (fun i => tailtay18T (b i) (-log (g i)) - (log (g i))^2 * tailtay18C)
      F (𝓝 0) := by
  have hh : ∀ᶠ i in F, |-log (g i)| ≤ |log x|+|log M| := by
    filter_upwards [hg] with i hi
    rw [abs_neg,abs_le]
    constructor
    · linarith only [neg_le_abs (log x),abs_nonneg (log M),Real.log_le_log hx hi.1]
    linarith only [le_abs_self (log M),abs_nonneg (log x),
      Real.log_le_log (hx.trans_le hi.1) hi.2]
  simpa only [neg_sq] using tailtay18_error hb hh

theorem tailtay18_moderate (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto (fun i => log (g i) / centerlaw18K (b i)) F (𝓝 0)) :
    Tendsto (fun i => (tailtay18T (b i) (-log (g i)) - (log (g i))^2 * tailtay18C) /
      (1+(log (g i))^2)) F (𝓝 0) := by
  have h := hg.neg
  simp only [neg_zero,← neg_div] at h
  simpa only [neg_sq] using tailtay18_weighted (g:=fun i => -log (g i)) hb h

end Selection
