import ZoneSelected
import LastTrue

noncomputable section
open Set Real
namespace Selection

theorem zone_actual_last {y : ℝ} (hy : y ∈ Icc (-3:ℝ) 3) :
    0 < zoneB (zoneJobAt ⟨31,by decide⟩) y := by
  rw [zone_tail_index,show (3.50:ℝ) = 3.5 by norm_num]
  exact zone_exit_grid hy

theorem zone_31_sufficient (h : zoneCoeff31) {y : ℝ} (hy : y ∈ Icc (-3:ℝ) 3) :
    gridTests y := by
  have hx (j : ZoneJob) (hj : j ∈ zoneJobs) : 0 < zoneB j y := by
    obtain ⟨i,rfl⟩ := zoneJobAt_cover hj
    by_cases hi : i.val < 31
    · exact zone_row_positive _ (h ⟨i.val,hi⟩) hy
    have he : i = ⟨31,by decide⟩ := Fin.ext (by change i.val = 31; omega)
    rw [he]
    exact zone_actual_last hy
  exact ⟨hx (.line none (-1.625)) (List.mem_cons_self ..),
    zone_work_of_positive fun j hj => hx j (List.mem_cons_of_mem _ hj)⟩

theorem PriceSolution.two_of_31 {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}
    (hs : PriceSolution α h p v) (ha : 1.23 ≤ α) (hn : 4 ≤ (positiveSupport p).card)
    (hc : zoneCoeff31) : (positiveMasses p).card ≤ 2 :=
  hs.two_of_grid ha hn fun _ hy => zone_31_sufficient hc (Ioo_subset_Icc_self hy)

end Selection
