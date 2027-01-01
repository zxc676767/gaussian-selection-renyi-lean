import Run18LawCases

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {t D T : ℝ}

def law18Error {k : ℕ} (q : Fin k → ℝ) (a u : ℝ) :=
  |floor18U (positiveSupport q).card a - apex18Goal k a u|

theorem law18_far (hb : Tendsto b l (𝓝[>] 0))
    (ho : ∀ᶠ i in l, 0 < h i ∧ Orbit11Opt false (1+b i) (h i) (p i))
    (he : ∀ᶠ i in l, 4 ≤ max (rare18T (b i) (h i)) 0 ∨ 4 ≤ floor18T (b i) (h i)) :
    Tendsto (fun i => law18Error (p i) (b i) (h i)) l (𝓝 0) := by
  have hc : Tendsto b l (𝓝 0) := rare18_zero.comp hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (floor18_mesh_limit hc)
  · exact Eventually.of_forall fun _ => abs_nonneg _
  filter_upwards [ho,he,hb.eventually (Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/5))]
    with i hi hh hp using (apex18_uniform hp hi.1 hi.2 hh).2

theorem Law18Plan.error {f : Ultrafilter ι} (s : Law18Plan f b h p D t) :
    Tendsto (fun i => law18Error (p i) (b i) (h i)) f (𝓝 0) := by
  have hn : ∀ᶠ i in f, 0 ≤ floor18U (n i) (b i) := by
    filter_upwards [s.opt,s.bopt] with i hi hh
    have hv := apex18_basic hh.1 hi.2
    exact (mul_nonneg (by linarith only [hh.1] : 0 ≤ 2*b i) hi.1.le).trans (hv.1.trans hv.2)
  rcases law18_alternative hn with ⟨T,_,ht⟩|ht
  · have he := ((s.finite ht).sub (ht.min s.target)).abs
    rw [sub_self,abs_zero] at he
    exact he
  have hc : Tendsto (fun i => apex18Goal (n i) (b i) (h i)) f (𝓝 (max t (crest18U D))) := by
    apply s.target.congr'
    let M := max t (crest18U D) + 1
    have hm : max t (crest18U D) < M := by unfold M; linarith
    filter_upwards [(tendsto_order.mp s.target).2 _ hm,ht.eventually (eventually_ge_atTop M)]
      with i hi hh using (min_eq_right (hi.le.trans hh)).symm
  have he := ((s.infinite ht).sub hc).abs
  rw [sub_self,abs_zero] at he
  exact he

end Selection
