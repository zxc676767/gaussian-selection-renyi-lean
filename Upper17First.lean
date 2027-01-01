import Upper17Roster

noncomputable section
open Set Real
namespace Selection

/-- Among positive layers up to the sufficient bound, keep exactly
those whose deduplicated count is the full count. -/
def upper17Hits (n : ℕ) (α h : ℝ) :=
  (Finset.Icc 1 (upper17BinLimit n α h)).filter fun j =>
    upper17Size n α h j = upper17Size n α h (upper17BinLimit n α h)

def upper17First (n : ℕ) (α h : ℝ) :=
  (insert (upper17BinLimit n α h) (upper17Hits n α h)).min' (Finset.insert_nonempty _ _)

def upper17Misses (n : ℕ) (α h : ℝ) :=
  (Finset.Icc 1 (upper17BinLimit n α h)).filter fun j =>
    upper17Size n α h j ≠ upper17Size n α h (upper17BinLimit n α h)

def upper17Stable (n : ℕ) (α h : ℝ) := (upper17Misses n α h).sup id + 1

variable {n d : ℕ} [NeZero n] {α h : ℝ}

theorem upper17_complete_after (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hd : upper17BinLimit n α h ≤ d) : Upper17Complete n α h d :=
  fun _ => upper17_roster ha hh hd

theorem upper17_first_hit (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    upper17First n α h ∈ upper17Hits n α h := by
  have ht : upper17BinLimit n α h ∈ upper17Hits n α h :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨upper17_cut_pos ha hh,le_rfl⟩,rfl⟩
  have hmem : upper17First n α h ∈ insert (upper17BinLimit n α h) (upper17Hits n α h) :=
    Finset.min'_mem _ _
  rwa [Finset.insert_eq_of_mem ht] at hmem

/-- First positive layer that is exact. Monotonicity is not assumed. -/
theorem upper17_first_exact (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    IsLeast {d : ℕ | 0 < d ∧ Upper17Complete n α h d} (upper17First n α h) := by
  obtain ⟨hj,he⟩ := Finset.mem_filter.mp (upper17_first_hit ha hh)
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
  refine ⟨⟨h₁,(upper17_size_iff ha hh).mp he⟩,?_⟩
  rintro d ⟨hd,hc⟩
  by_cases ht : d ≤ upper17BinLimit n α h
  · exact Finset.min'_le _ d (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hd,ht⟩,(upper17_size_iff ha hh).mpr hc⟩))
  exact h₂.trans (le_of_not_ge ht)

theorem upper17_bad_layer (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    d ∈ upper17Misses n α h ↔ 0 < d ∧ ¬Upper17Complete n α h d := by
  rw [upper17Misses,Finset.mem_filter,Finset.mem_Icc,ne_eq,upper17_size_iff ha hh]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,le_of_not_ge
    (fun hd => h.2 (upper17_complete_after ha hh hd))⟩,h.2⟩⟩

end Selection
