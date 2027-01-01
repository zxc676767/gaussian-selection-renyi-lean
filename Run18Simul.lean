import Run18Joint

/-! Two distinct minima for all dimensions simultaneously. No assumption
of monotone completeness as the bin count increases is used. -/
noncomputable section
open Real Set
open scoped Classical
namespace Selection

def run18Together (D : ℕ) (A H : ℕ → ℝ) :=
  let u := run18Uniform D A H
  let s := (Finset.Icc 1 u).filter (Run18Finite D A H)
  (insert u s).min' (Finset.insert_nonempty _ _)

variable {D : ℕ} {A H : ℕ → ℝ}

theorem run18_uniform (ha : Run18Orders D A) (H : ℕ → ℝ) :
    IsLeast {d : ℕ | 0 < d ∧ ∀ j ≥ d, Run18Common A H j} (run18Uniform D A H) :=
  ⟨(run18_uniform_iff ha).mp le_rfl,fun _ h => (run18_uniform_iff ha).mpr h⟩

theorem run18_together (ha : Run18Orders D A) (H : ℕ → ℝ) :
    IsLeast {d : ℕ | 0 < d ∧ Run18Common A H d} (run18Together D A H) := by
  let u := run18Uniform D A H
  let s := (Finset.Icc 1 u).filter (Run18Finite D A H)
  have hm : run18Together D A H ∈ insert u s := Finset.min'_mem _ _
  obtain ⟨hu,ht⟩ := (run18_uniform ha H).1
  have hmin (d : ℕ) (hd : d ∈ insert u s) : run18Together D A H ≤ d := Finset.min'_le _ d hd
  constructor
  · rcases Finset.mem_insert.mp hm with he|he
    · rw [he]
      exact ⟨hu,ht _ le_rfl⟩
    obtain ⟨hg,hf⟩ := Finset.mem_filter.mp he
    have hd : 0 < run18Together D A H := (Finset.mem_Icc.mp hg).1
    exact ⟨hd,(run18_finite ha hd).mpr hf⟩
  rintro d ⟨hd,hc⟩
  rcases le_total u d with h|h
  · exact (hmin u (Finset.mem_insert_self _ _)).trans h
  exact hmin d (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hd,h⟩,(run18_finite ha hd).mp hc⟩))

theorem run18_zero_common (ha : Run18Orders D A) :
    Run18Common A H 0 ↔ ∀ n : ℕ, 0 < n → H n ∉ Ioo 0 (log n) := by
  constructor
  · intro h n hn hi
    haveI : NeZero n := ⟨hn.ne'⟩
    exact lt_irrefl _ (run18_core_pos (ha.order n) hi (h n))
  intro h n inst
  exact run18_edge_ready (ha.order n) (h n (NeZero.pos n)) _

end Selection
