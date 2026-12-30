import ZoneFixed

/-! Closed indices for the remaining finite inequalities. -/
noncomputable section
namespace Selection

def zoneJobAt (i : Fin 32) := zoneJobs.get ⟨i,by rw [zoneJobs_count];exact i.isLt⟩

theorem zoneJobAt_mem (i : Fin 32) : zoneJobAt i ∈ zoneJobs :=
  List.get_mem _ _

theorem zoneJobAt_cover {j : ZoneJob} (hj : j ∈ zoneJobs) :
    ∃ i : Fin 32, zoneJobAt i = j := by
  obtain ⟨⟨i,hi⟩,he⟩ := List.mem_iff_get.mp hj
  exact ⟨⟨i,by rw [← zoneJobs_count];exact hi⟩,he⟩

def ZoneRow (i : Fin 32) : Prop :=
  ∀ k : Fin 8193, (1:ℝ)/10^18 ≤ zoneNormalized (zoneJobAt i) k

theorem zone_rows_iff : zoneCoeff32 ↔ ∀ i : Fin 32, ZoneRow i := by
  constructor
  · exact fun h i k => h _ (zoneJobAt_mem i) k (Nat.le_of_lt_succ k.isLt)
  intro h j hj k hk
  obtain ⟨i,rfl⟩ := zoneJobAt_cover hj
  exact h i ⟨k,Nat.lt_succ_of_le hk⟩

end Selection
