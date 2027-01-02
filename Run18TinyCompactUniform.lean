import Run18TailFlatFilter

/-! A product filter turns pathwise bounds into one integer bound over a compact set, without a prescribed modulus. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinycompact18_uniform {K : Set ℝ} (hK : IsCompact K)
    (A : ℝ → ℝ → ℝ) (T : ℕ → ℝ → ℝ → Prop)
    (H : ∀ (G : Filter (ℝ × ℕ)) (f : ℝ × ℕ → ℝ) (m : ℝ), m ∈ K →
      Tendsto Prod.fst G (𝓝[>] 0) → Tendsto Prod.snd G atTop →
      Tendsto (fun i => A i.1 (f i)) G (𝓝 m) → ∀ᶠ i in G, T i.2 i.1 (f i)) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, A u h ∈ K → T d u h := by
  let B (i : ℝ × ℕ) (h : ℝ) := A i.1 h ∈ K ∧ ¬ T i.2 i.1 h
  have he : ∀ᶠ i in (𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℕ), ∀ h, B i h → False := by
    apply tailflat18_filter
    intro G _ hG f hf
    let U := Ultrafilter.of G
    have hu : (U : Filter (ℝ × ℕ)) ≤ G := Ultrafilter.of_le G
    have hz := hf.filter_mono hu
    have hs : K ∈ U.map (fun i => A i.1 (f i)) := hz.mono fun _ hi => hi.1
    obtain ⟨m,hk,ht⟩ := hK.ultrafilter_le_nhds' _ hs
    obtain ⟨i,hb,ho⟩ := (hz.and (H U f m hk
      (tendsto_fst.mono_left (hu.trans hG)) (tendsto_snd.mono_left (hu.trans hG)) ht)).exists
    exact hb.2 ho
  obtain ⟨S,hS,hT⟩ := mem_prod_iff_right.mp he
  obtain ⟨d,hd,hd'⟩ := ((eventually_mem_set.mpr hS).and (eventually_gt_atTop 0)).exists
  refine ⟨d,hd',?_⟩
  filter_upwards [hT] with u hu
  exact fun h hh => Classical.byContradiction fun ht => hu d hd h ⟨hh,ht⟩

end Selection
