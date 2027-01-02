import Run18TailUniformPath
import Run18TailUniformAverage
import Run18ShiftPairVector

/-! Uniform total error in fixed dimension, including vectors on
all boundary faces. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y M a ε : ℝ}

variable {g : ι → ℝ} {n : ℕ} {p : Fin n → ℝ} {Y : ι → Fin n → ℝ}

theorem tailunif18_pos : 0 < tailtay18C := by
  unfold tailtay18C
  linarith only [horizon18_root.1]

theorem tailunif18_size (hb : Tendsto b F (𝓝[>] 0)) (M : ℝ) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ (n : ℕ) (p : Fin n → ℝ), (∀ k, p k ∈ Icc (0:ℝ) M) →
      |(∑ k, tailcost18U (b i) (p k)) - tailtay18C * shiftpair18Cost p| ≤ ε*n := by
  filter_upwards [tailunif18_weighted hb M he] with i hi
  intro n p hp
  simpa [shiftpair18Cost] using hi n (fun _ => 1) p (fun _ => zero_le_one) hp

theorem tailunif18_total (hb : Tendsto b F (𝓝[>] 0)) (M : ℝ) (n : ℕ) :
    TendstoUniformlyOn (fun i (p : Fin n → ℝ) => ∑ k : Fin n, tailcost18U (b i) (p k))
      (fun p => tailtay18C * shiftpair18Cost p) F {p | ∀ k, p k ∈ Icc (0:ℝ) M} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hn : 0 < (n:ℝ)+1 := by positivity
  have ht := div_pos hε hn
  filter_upwards [tailunif18_size hb M ht] with i hi
  intro p hp
  rw [dist_comm,Real.dist_eq]
  apply (hi n p hp).trans_lt
  exact (mul_lt_mul_of_pos_left (lt_add_one (n:ℝ)) ht).trans_eq
    (div_mul_cancel₀ _ hn.ne')

end Selection
