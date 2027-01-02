import Run18TinyLiftSupport

/-! Transport the two adjacent winning classes, including either type of equality case, from support data alone. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinylift18_valid [NeZero n] {d : ℕ} {z : ℕ × ℕ}
    (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2)) (hd : d ≤ n)
    (hv : tailzone18Valid d (1+u) h z)
    (he : trsupp18Sizes d u h = trsupp18Sizes n u h) :
    tailzone18Valid n (1+u) h z := by
  have hs := he.symm.trans (trsupp18_sizes hv)
  have hf (p : Fin (n+1) → ℝ) (ho : Orbit11Opt false (1+u) h p) :
      (positiveSupport p).card = 1+z.1 ∨ (positiveSupport p).card = 1+z.2 := by
    have hm : (positiveSupport p).card ∈ trsupp18Sizes n u h := ⟨p,ho,rfl⟩
    rwa [hs,Set.mem_insert_iff,Set.mem_singleton_iff] at hm
  refine ⟨hv.1,hv.2.1.trans hd,?_⟩
  rcases hv.2.2 with ⟨hz,_⟩ | ⟨hz,_⟩
  · refine Or.inl ⟨hz,tailflat18_class (lt_add_of_pos_right _ hu) hh hv.1 ?_⟩
    intro p hp
    have hl := hf p hp
    rw [hz,or_self] at hl
    exact tinylift18_pattern hu hh hp hl
  refine Or.inr ⟨hz,?_,tinylift18_win hu hh ?_,tinylift18_win hu hh ?_⟩
  · intro p hp
    exact (hf p hp).imp (tinylift18_pattern hu hh hp) (tinylift18_pattern hu hh hp)
  · rw [hs]
    exact Or.inl rfl
  · rw [hs]
    exact Or.inr rfl

end Selection
