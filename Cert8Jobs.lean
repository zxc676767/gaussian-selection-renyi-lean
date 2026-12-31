import GridFixedSum

/-! Replace the marked real job endpoints by exact integer panel
indices, including the no-cutoff first row. -/
noncomputable section
open Finset
namespace Selection

def cert8Ends : List (Option ℕ × ℕ) :=
  [(none,8),
   (some 10,8),
   (some 10,11),
   (some 12,11),
   (some 12,14),
   (some 16,14),
   (some 16,18),
   (some 19,18),
   (some 19,20),
   (some 21,20),
   (some 21,22),
   (some 23,22),
   (some 23,24),
   (some 26,24),
   (some 26,27),
   (some 28,27),
   (some 28,29),
   (some 30,29),
   (some 30,31),
   (some 32,31),
   (some 32,34),
   (some 35,34),
   (some 35,36),
   (some 37,36),
   (some 37,38),
   (some 39,38),
   (some 39,40),
   (some 41,40),
   (some 41,42),
   (some 43,42),
   (some 43,44)]

def cert8CodeAt (i : Fin 31) := cert8Ends.get ⟨i.val,i.isLt⟩

def cert8LineJob (r : Option ℕ × ℕ) := ZoneJob.line (r.1.map zoneZ) (zoneZ r.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem cert8_jobs : cert8Ends.map cert8LineJob ++ [.tail 3.5] = zoneJobs := by
  norm_num [cert8Ends,cert8LineJob,zoneZ,zoneTick,List.getD,zoneJobs,zoneWork,zonePanels]

theorem cert8_job (i : Fin 31) : zoneJobAt i.castSucc = cert8LineJob (cert8CodeAt i) := by
  have h : zoneJobs[i.val]? = some (cert8LineJob (cert8CodeAt i)) := by
    rw [← cert8_jobs,List.getElem?_append_left (by rw [List.length_map];exact i.isLt),
      List.getElem?_map,List.getElem?_eq_getElem i.isLt]
    rfl
  rw [List.getElem?_eq_getElem (by rw [zoneJobs_count];exact i.isLt.trans (by decide))] at h
  exact Option.some.inj h

set_option maxRecDepth 4000 in
theorem cert8_end_bounds : ∀ i : Fin 31,
    (cert8CodeAt i).1.getD 0 ≤ 55 ∧ (cert8CodeAt i).2 ≤ 55 := by decide +kernel

theorem cert8_tick_start {i : ℕ} (hi : i ≤ 55) : gridFixedStart (zoneZ i) = i := by
  have h : (range 55).filter (fun j => zoneZ j < zoneZ i) = range i := by
    ext j
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨hj,he⟩
      exact lt_of_not_ge fun h => he.not_le (grid_panel_mono h hj.le)
    intro hj
    exact ⟨hj.trans_le hi,zone_mesh_strict hj hi⟩
  rw [gridFixedStart,h,card_range]

theorem cert8_cut_tick (a : Option ℕ) :
    (a.map zoneZ).getD (-10) = zoneZ (a.getD 0) := by
  cases a with
  | none => norm_num [zoneZ,zoneTick,List.getD]
  | some n => rfl

end Selection
