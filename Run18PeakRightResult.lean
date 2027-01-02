import Run18PeakRightWinner

/-! For fixed dimension at least four, the unique shape threshold is a genuine tie. Both kinds of maximizing law exist at that entropy for all sufficiently small positive order excess. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem peakright18_split (hc : 1 < c) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, peakpin18Split c u (peakcut18H c u) := by
  filter_upwards [self_mem_nhdsWithin,(peakcut18_result hc).2,
    peakright18_win hc,peakpair18_result hc] with u hu he hw hn
  have hs := ((he _).mpr rfl).interior
  obtain ⟨p,hp,ho⟩ := hw
  have ha := lt_add_of_pos_right (1:ℝ) (show 0 < u from hu)
  exact ⟨p,ho,(ordmax18_options hc.le ha ⟨hs.1,hs.2.le⟩ ho).resolve_left fun ht =>
    hn p ho.1 ho.2.1 ht hp⟩

theorem peakright18_result (hc : 1 < c) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, PeakCut18Shape c u (peakcut18H c u) ∧
      ∀ h ∈ Ioc (0:ℝ) (log 2),
        (peakpin18Flat c u h ↔ h ≤ peakcut18H c u) ∧
        (peakpin18Split c u h ↔ peakcut18H c u ≤ h) := by
  filter_upwards [self_mem_nhdsWithin,(peakcut18_result hc).2,
    peakright18_split hc] with u hu he ht
  have hs := (he _).mpr rfl
  refine ⟨hs,?_⟩
  intro h hh
  rcases lt_trichotomy h (peakcut18H c u) with hl|hl|hl
  · obtain ⟨hf,hn,_⟩ := hs.below h ⟨hh.1,hl⟩
    exact ⟨iff_of_true hf hl.le,iff_of_false hn (not_le_of_gt hl)⟩
  · subst h
    exact ⟨iff_of_true (peakbd18_result hc.le hu hs) le_rfl,iff_of_true ht le_rfl⟩
  obtain ⟨hf,hn,_⟩ := hs.above h ⟨hl,hh.2⟩
  exact ⟨iff_of_false hn (not_le_of_gt hl),iff_of_true hf hl.le⟩

end Selection
