import Run18RateWindowHigh

/-! For all dimensions above a fixed cutoff, the entire set of optimal sizes up to the cutoff is either empty or specified by the same ordered table. The conclusion holds at every positive entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratewindow18_result (d : ℕ) [NeZero d] :
    ∀ᶠ u : ℝ in 𝓝[>] 0, StrictMono (ratewindow18H d u) ∧
      ∀ n ≥ d, ∀ h > (0:ℝ), (trsupp18Sizes n u h ∩ Iic (d+1) = ∅) ∨
        trsupp18Sizes n u h ∩ Iic (d+1) = ratewindow18Set d u h := by
  filter_upwards [ratewindow18_table d,self_mem_nhdsWithin] with u ht hu
  refine ⟨ht.1,?_⟩
  intro n hn h hh
  rcases (trsupp18Sizes n u h ∩ Iic (d+1)).eq_empty_or_nonempty with he|he
  · exact Or.inl he
  right
  obtain ⟨k,hk,hle⟩ := he
  rcases lt_or_ge h (log ↑(d+1 : ℕ)) with hl|hl
  · have hw := (ratetransfer18_down hu hn hle hk).2
    rw [← ratetransfer18_eq hu hn hw]
    exact trsupp18_explicit (ht.2.2 h ⟨hh,hl⟩)
  rw [ratewindow18_high ht hl]
  ext l
  constructor
  · intro hv
    exact Set.mem_singleton_iff.mpr (ratewindow18_size hu hl hv.1 hv.2)
  intro hv
  have hv' := Set.mem_singleton_iff.mp hv
  rw [hv'.trans (ratewindow18_size hu hl hk hle).symm]
  exact ⟨hk,hle⟩

end Selection
