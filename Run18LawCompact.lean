import Run18CrestContinuous
import Run18ApexUniform
import Run18GiniMatch

/-! Elementary compactness alternatives for nonnegative real scales. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {t D T : ℝ}

theorem law18_bounded {f : Ultrafilter ι} {x : ι → ℝ} {M : ℝ}
    (he : ∀ᶠ i in f, x i ∈ Icc (0:ℝ) M) :
    ∃ a : ℝ, 0 ≤ a ∧ Tendsto x f (𝓝 a) := by
  have hx : Icc (0:ℝ) M ∈ Ultrafilter.map x f := he
  obtain ⟨a,ha,ht⟩ := (isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc) _ hx
  exact ⟨a,ha.1,ht⟩

theorem law18_alternative {f : Ultrafilter ι} {x : ι → ℝ}
    (he : ∀ᶠ i in f, 0 ≤ x i) :
    (∃ a : ℝ, 0 ≤ a ∧ Tendsto x f (𝓝 a)) ∨ Tendsto x f atTop := by
  by_cases ha : ∃ a : ℝ, 0 ≤ a ∧ Tendsto x f (𝓝 a)
  · exact Or.inl ha
  right
  refine tendsto_atTop.2 fun a => ?_
  have hh : ∀ᶠ i in f, x i ≤ a ∨ a ≤ x i := Eventually.of_forall fun _ => le_total _ _
  exact (Ultrafilter.eventually_or.mp hh).resolve_left fun h' =>
    ha (law18_bounded (M := a) (he.and h'))

theorem law18_crest (hD : 0 ≤ D)
    (hd : Tendsto (fun i => max (rare18T (b i) (h i)) 0) l (𝓝 D)) :
    Tendsto (fun i => crest18U (max (rare18T (b i) (h i)) 0)) l (𝓝 (crest18U D)) := by
  exact (crest18_cont D hD).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hd,Eventually.of_forall fun i => le_max_right (rare18T (b i) (h i)) 0⟩)

end Selection
