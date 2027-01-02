import Run18PeakBoundaryResult

/-! A closed constraint on maximizing laws persists at a right limit of entropy levels. Strict increase of the optimum supplies the comparison with the entire limiting fiber. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem peakright18_closed {K : Set (Fin (n+1) → ℝ)} (ha : 1 < a)
    (hk : IsClosed K)
    (hv : ∀ᶠ y in 𝓝[>] s, ∃ p ∈ K, Orbit11Opt true a y p) :
    ∃ p ∈ K, Orbit11Opt true a s p := by
  let U := Ultrafilter.of (𝓝[>] s)
  have hu : (U : Filter ℝ) ≤ 𝓝[>] s := Ultrafilter.of_le _
  let P (y : ℝ) := Classical.epsilon (fun p => p ∈ K ∧ Orbit11Opt true a y p)
  have he : ∀ᶠ y in (U : Filter ℝ), P y ∈ K ∧ Orbit11Opt true a y (P y) :=
    (hv.filter_mono hu).mono fun _ h => Classical.epsilon_spec h
  have hl : IsCompact {q : Fin (n+1) → ℝ | Law q} := isCompact_stdSimplex (Fin (n+1))
  have hm : {q | Law q} ∩ K ∈ U.map P := he.mono fun _ h => ⟨h.2.1,h.1⟩
  obtain ⟨p,hp,ht⟩ := (hl.inter_right hk).ultrafilter_le_nhds' (U.map P) hm
  have ht' : Tendsto P (U : Filter ℝ) (𝓝[{q | Law q}] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,he.mono fun _ h => h.2.1⟩
  have hs : Tendsto (fun y => entropy a (P y)) (U : Filter ℝ) (𝓝 s) :=
    (tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)).congr'
      (he.mono fun _ h => h.2.2.1.symm)
  refine ⟨p,hp.2,hp.1,tendsto_nhds_unique
    ((entropy_continuousOn _ ha p hp.1).tendsto.comp ht') hs,isMaxOn_iff.mpr ?_⟩
  rintro q ⟨hq,hq'⟩
  apply ge_of_tendsto ((gaussianWidth_continuous _ p hp.1).tendsto.comp ht')
  have hy : ∀ᶠ y in (U : Filter ℝ), s < y := hu self_mem_nhdsWithin
  filter_upwards [he,hy] with y h hy'
  have ho : IsMaxOn gaussianWidth {q | Law q ∧ entropy a q = entropy a (P y)} (P y) := by
    rw [h.2.2.1]
    exact h.2.2.2
  exact (gaussian_max_strict ha hq h.2.1 (hq'.trans_lt (hy'.trans_eq h.2.2.1.symm)) ho).le

end Selection
