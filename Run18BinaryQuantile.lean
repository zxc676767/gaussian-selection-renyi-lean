import Run18BinaryCrossing

/-! Quantile transport to a shifted maximum. The source coordinate
is the standard normal threshold, with range the full real line. -/
noncomputable section
open Real Set Finset Filter
open scoped Topology
namespace Selection

variable {ι : Type*} [Fintype ι]

def bin18CDF (a : ι → ℝ) (x : ℝ) := ∏ i, gaussianPhi (x+a i)

theorem bin18_cdf_mono (a : ι → ℝ) : Monotone (bin18CDF a) := by
  intro x y h
  exact prod_le_prod (fun _ _ => (gaussianPhi_pos _).le)
    (fun _ _ => gaussianPhi_strict.monotone (add_le_add_right h _))

theorem bin18_cont (a : ι → ℝ) : Continuous (bin18CDF a) := by
  have h := continuous_iff_continuousAt.mpr fun x => (gaussianPhi_deriv x).continuousAt
  unfold bin18CDF
  exact continuous_finset_prod _ fun _ _ => h.comp (continuous_id.add continuous_const)

variable [Nonempty ι]

theorem bin18_limits (a : ι → ℝ) :
    Tendsto (bin18CDF a) atBot (𝓝 0) ∧ Tendsto (bin18CDF a) atTop (𝓝 1) := by
  have hl (i : ι) : Tendsto (fun t => gaussianPhi (t+a i)) atBot (𝓝 0) :=
    triad_Phi_bot.comp (tendsto_atBot_add_const_right atBot (a i) tendsto_id)
  have hr (i : ι) : Tendsto (fun t => gaussianPhi (t+a i)) atTop (𝓝 1) :=
    triad_Phi_top.comp (tendsto_atTop_add_const_right atTop (a i) tendsto_id)
  have h1 := tendsto_finset_prod (f := fun i x => gaussianPhi (x+a i))
    (a := fun _ => 0) univ (fun i _ => hl i)
  have h2 := tendsto_finset_prod (f := fun i x => gaussianPhi (x+a i))
    (a := fun _ => 1) univ (fun i _ => hr i)
  constructor
  · simpa [bin18CDF,Finset.prod_const, Fintype.card_ne_zero] using h1
  simpa [bin18CDF] using h2

theorem bin18_exists (a : ι → ℝ) (u : ℝ) : ∃ x, bin18CDF a x = gaussianPhi u := by
  obtain ⟨hl,hr⟩ := bin18_limits a
  obtain ⟨s,hs⟩ := (hl.eventually (Iio_mem_nhds (gaussianPhi_pos u))).exists
  obtain ⟨t,ht⟩ := (hr.eventually (Ioi_mem_nhds (gaussianPhi_lt_one u))).exists
  exact intermediate_value_univ s t (bin18_cont a) ⟨le_of_lt hs,le_of_lt ht⟩

def bin18Q (a : ι → ℝ) (u : ℝ) := (bin18_exists a u).choose

theorem bin18_eval (a : ι → ℝ) (u : ℝ) : bin18CDF a (bin18Q a u) = gaussianPhi u :=
  (bin18_exists a u).choose_spec

theorem bin18_increase (a : ι → ℝ) : StrictMono (bin18Q a) := by
  intro u v huv
  by_contra! hh
  have hg := bin18_cdf_mono a hh
  rw [bin18_eval,bin18_eval] at hg
  exact (gaussianPhi_strict huv).not_le hg

end Selection
