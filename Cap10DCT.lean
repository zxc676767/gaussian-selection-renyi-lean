import Cap10Core

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem cap10_moment_lim {x : ℕ → ℝ} {p : ℕ → ℝ → ℝ} {y B : ℝ} {q : ℝ → ℝ}
    (h : ∀ i, Cap10Law (x i) (p i)) (hb : ∀ i t, p i t ≤ B)
    (hy : Tendsto x atTop (𝓝 y)) (hq : ∀ t, Tendsto (fun i => p i t) atTop (𝓝 (q t)))
    {g : ℝ → ℝ} (hg : Pg9 g) :
    Tendsto (fun i => cap10Int (x i) (p i) g) atTop (𝓝 (cap10Int y q g)) := by
  obtain ⟨hc,k,d,_,he⟩ := hg
  apply tendsto_integral_of_dominated_convergence
    (fun t => gaussianPDFReal 0 1 t * pg9B t ^ k * (B*d))
    (fun i => ((cap10_meas _ (h i).mono).mul hc.measurable).aestronglyMeasurable)
    ((pg9_max k).mul_const _)
  · intro i
    filter_upwards with t
    have hu := pg9_kernel (h i).offset (h i).nn (hb i) t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hu.1]
    exact (mul_le_mul hu.2 (he t) (abs_nonneg _) (hu.1.trans hu.2)).trans (le_of_eq (by ring))
  filter_upwards with t
  have ht : Tendsto (fun i => gaussianPhi (t-x i)) atTop (𝓝 (gaussianPhi (t-y))) :=
    (gaussianPhi_deriv _).continuousAt.tendsto.comp (tendsto_const_nhds.sub hy)
  exact ((tendsto_const_nhds.mul ht).mul (hq t)).mul tendsto_const_nhds

theorem cap10_bend_lim {x : ℕ → ℝ} {p : ℕ → ℝ → ℝ} {y : ℝ} {q : ℝ → ℝ}
    (h : ∀ i, Cap10Law (x i) (p i))
    (hy : Tendsto x atTop (𝓝 y)) (hq : ∀ t, Tendsto (fun i => p i t) atTop (𝓝 (q t))) :
    Cap10Bend y q := by
  have hm : Monotone q := fun a b hab => le_of_tendsto_of_tendsto
    (hq a) (hq b) (Eventually.of_forall fun i => (h i).mono hab)
  intro a b c hab hbc ha
  obtain ⟨u,hu,hpu⟩ := ha
  have hz (t : ℝ) : Tendsto (fun i => osc9Z (x i) t) atTop (𝓝 (osc9Z y t)) := by
    have he : Tendsto (fun i => gaussianPhi (t-x i)) atTop (𝓝 (gaussianPhi (t-y))) :=
      (gaussianPhi_deriv _).continuousAt.tendsto.comp (tendsto_const_nhds.sub hy)
    exact he.log (gaussianPhi_pos _).ne'
  have hl (t : ℝ) (ht : u < t) := (hq t).log (hpu.trans_le (hm ht.le)).ne'
  have ha := hl a hu
  have hb := hl b (hu.trans hab)
  have hc := hl c ((hu.trans hab).trans hbc)
  apply le_of_tendsto_of_tendsto ((hc.sub hb).mul ((hz b).sub (hz a)))
    ((hb.sub ha).mul ((hz c).sub (hz b)))
  filter_upwards [(hq u).eventually (Ioi_mem_nhds hpu)] with i hi
  exact (h i).bend a b c hab hbc ⟨u,hu,hi⟩

end Selection
