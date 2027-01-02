import Run18TwinCompareResult
import Fill15Final

/-! Every nonuniform winning row is attained on the signed line at its prescribed entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}

theorem twinslots18_branch (ha : 1 < α) (hm : 0 < m) (hh : 0 < h)
    (hu : h < log ((m+1:ℕ):ℝ)) :
    ∃ d, twinlevel18H 1 m α d = h ∧ twinray18W 1 m d = list12Cost α h (m+1) := by
  have h₀ : h ∈ Ioo (log (1:ℕ)) (log ((1:ℕ)+(m:ℝ))) := by
    simpa only [Nat.cast_add,Nat.cast_one,log_one,add_comm (m:ℝ),Set.mem_Ioo] using
      (show 0 < h ∧ h < log ((m+1:ℕ):ℝ) from ⟨hh,hu⟩)
  have hr : ∃ d, twinlevel18H 1 m α d = h ∧
      twinray18W 1 m d = orbit11Track 1 0 m α h (1/2) := by
    obtain ⟨d,hd,he⟩ := twininverse18_exists zero_lt_one hm ha h₀
    exact ⟨d,he,by rw [← he,twinlevel18_result zero_lt_one hm ha hd]⟩
  rw [gaussian15_cost ha,list12Endpoints,if_neg hu.ne,Nat.add_sub_cancel]
  split
  next hl =>
    rcases le_total (orbit11Track 1 0 m α h (1/2)) (orbit11Track m 0 1 α h (1/2)) with hc|hc
    · rwa [min_eq_left hc]
    rw [min_eq_right hc]
    obtain ⟨d,hd,he⟩ := twininverse18_exists hm zero_lt_one ha
      (h:=h) ⟨hl,by simpa only [Nat.cast_add,Nat.cast_one] using hu⟩
    exact ⟨-d,by rw [twinlevel18_reflect,neg_neg,he],
      by rw [twinray18_reflect,neg_neg,← he,twinlevel18_result hm zero_lt_one ha hd]⟩
  exact hr

end Selection
