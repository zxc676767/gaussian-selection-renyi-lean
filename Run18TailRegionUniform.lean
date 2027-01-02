import Run18TailFlatFilter

/-! Compactness converts a limit test on arbitrary filters into uniformity for all admissible entropies. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

theorem tailreg18_uniform {K : Set ℝ} (hK : IsCompact K) (A : ℝ → ℝ → ℝ)
    (T : ℝ → ℝ → Prop)
    (H : ∀ (G : Filter ℝ) (f : ℝ → ℝ) (m : ℝ), m ∈ K → G ≤ 𝓝[>] 0 →
      Tendsto (fun u => A u (f u)) G (𝓝 m) → ∀ᶠ u in G, T u (f u)) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, A u h ∈ K → T u h := by
  let B (u h : ℝ) := A u h ∈ K ∧ ¬ T u h
  have he : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, B u h → False := by
    apply tailflat18_filter
    intro G _ hG f hf
    let U := Ultrafilter.of G
    have hu : (U : Filter ℝ) ≤ G := Ultrafilter.of_le G
    have hz := hf.filter_mono hu
    have hs : K ∈ U.map (fun u => A u (f u)) := hz.mono fun _ hi => hi.1
    obtain ⟨m,hk,ht⟩ := hK.ultrafilter_le_nhds' _ hs
    obtain ⟨u,hb,ho⟩ := (hz.and (H U f m hk (hu.trans hG) ht)).exists
    exact hb.2 ho
  filter_upwards [he] with u hu
  exact fun h hh => Classical.byContradiction fun ht => hu h ⟨hh,ht⟩

end Selection
