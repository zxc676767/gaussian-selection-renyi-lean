import Run18RateEndCut

/-! Uniform control throughout the closed interval from zero to the shrinking cutoff. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem rateend18_square (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => (b i)^2) F (𝓝 0) := by
  simpa only [zero_pow (by decide : 2 ≠ 0)] using ((tendsto_nhdsWithin_iff.mp hb).1.pow 2)

theorem rateend18_low (hb : Tendsto b F (𝓝[>] 0))
    (hg : ∀ᶠ i in F, g i ∈ Icc 0 ((b i)^2)) :
    Tendsto (fun i => tailcost18J (b i) (g i) / ratescale18R (b i)) F (𝓝 0) := by
  have ht := (rateend18_cut hb).const_mul (tailenv18L + |tailtay18C|)
  rw [mul_zero] at ht
  have he : ∀ᶠ i in F, |tailcost18J (b i) (g i) / ratescale18R (b i)| ≤
      (tailenv18L + |tailtay18C|) * (shiftpair18F ((b i)^2) / ratescale18R (b i)) := by
    filter_upwards [hg,(rateend18_square hb).eventually (gt_mem_nhds (exp_pos (-1))),
      tailcost18_error hb,ratescale18_pos hb] with i hi hx hu hr
    rw [abs_div,abs_of_pos hr,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hr.le
    apply (hu (g i) ⟨hi.1,hi.2.trans hx.le⟩).trans
    exact mul_le_mul_of_nonneg_left (rateend18_mono hi.1 (sq_nonneg (b i)) hi.2)
      (add_nonneg tailenv18_pos.le (abs_nonneg _))
  have ht' := ht.neg
  rw [neg_zero] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht' ht
    (he.mono fun _ hi => (abs_le.mp hi).1) (he.mono fun _ hi => (abs_le.mp hi).2)

theorem rateend18_small (hb : Tendsto b F (𝓝[>] 0))
    (hg : ∀ᶠ i in F, g i ∈ Icc 0 ((b i)^2)) :
    Tendsto (fun i => ratecost18E (b i) (g i)) F (𝓝 0) := by
  have h : Tendsto g F (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (rateend18_square hb) (hg.mono fun _ hi => hi.1) (hg.mono fun _ hi => hi.2)
  have hh := (rateend18_low hb hg).sub (((ratecost18_cont.tendsto 0).comp h).const_mul ratequant18A)
  rw [ratecost18_zero,mul_zero,sub_zero] at hh
  exact hh

end Selection
