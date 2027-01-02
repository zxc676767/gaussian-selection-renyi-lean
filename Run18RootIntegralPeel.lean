import Run18RootMassCell

/-! The least zero splits off a zero-free open interval and leaves exactly the remaining zero set on the right. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory

variable {F : ℝ → ℝ} {a b c x y : ℝ}

theorem rootintegral18_peel {S : Finset ℝ} (hmin : ∀ t ∈ S, c < t)
    (hs : ∀ t, t ∈ insert c S ↔ t ∈ Ioo a b ∧ F t = 0) :
    c ∈ Ioo a b ∧ F c = 0 ∧ (∀ t ∈ Ioo a c, F t ≠ 0) ∧
    ∀ t, t ∈ S ↔ t ∈ Ioo c b ∧ F t = 0 := by
  obtain ⟨hc,he⟩ := (hs c).mp (Finset.mem_insert_self c S)
  refine ⟨hc,he,?_,?_⟩
  · intro t ht ht'
    have hh := (hs t).mpr ⟨⟨ht.1,ht.2.trans hc.2⟩,ht'⟩
    rcases Finset.mem_insert.mp hh with h|h
    · exact ht.2.ne h
    exact ht.2.asymm (hmin t h)
  intro t
  constructor
  · intro ht
    obtain ⟨hh,hz⟩ := (hs t).mp (Finset.mem_insert_of_mem ht)
    exact ⟨⟨hmin t ht,hh.2⟩,hz⟩
  rintro ⟨ht,hz⟩
  have hh := (hs t).mpr ⟨⟨hc.1.trans ht.1,ht.2⟩,hz⟩
  exact (Finset.mem_insert.mp hh).resolve_left ht.1.ne'

end Selection
