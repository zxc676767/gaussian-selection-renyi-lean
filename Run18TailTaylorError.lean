import Run18TailTaylorRelative

/-! Absolute error for every bounded moving argument. The argument
itself need not converge. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t : ℝ}


variable {g a c : ι → ℝ} {M v : ℝ}

theorem tailtay18_error (hb : Tendsto b F (𝓝[>] 0))
    (hg : ∀ᶠ i in F, |g i| ≤ M) :
    Tendsto (fun i => tailtay18T (b i) (g i) - (g i)^2 * tailtay18C) F (𝓝 0) := by
  obtain ⟨q,hq,he⟩ := tailtay18_path hb (tailtay18_ratio hb hg)
  have hg' : ∀ᶠ i in F, |(g i)^2| ≤ M^2 := by
    filter_upwards [hg] with i hi
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  have ht := hq.sub_const tailtay18C
  rw [sub_self] at ht
  have hl := (tailtay18_mul_zero hg (centererr18_slope hb)).add (tailtay18_mul_zero hg' ht)
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards [he] with i hi
  rw [hi,mul_sub,← add_sub_assoc]
  rfl

theorem tailtay18_bounded (hg : Tendsto g F (𝓝 v)) :
    ∀ᶠ i in F, |g i| ≤ |v|+1 :=
  (hg.abs.eventually (gt_mem_nhds (show |v| < |v|+1 by linarith))).mono fun _ h => le_of_lt h

theorem tailtay18_limit (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 v)) :
    Tendsto (fun i => tailtay18T (b i) (g i)) F (𝓝 (v^2 * tailtay18C)) := by
  have h := (tailtay18_error hb (tailtay18_bounded hg)).add ((hg.pow 2).mul_const tailtay18C)
  simpa only [zero_add,sub_add_cancel] using h

end Selection
