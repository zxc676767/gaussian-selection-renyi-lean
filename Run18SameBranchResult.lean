import Run18SameBranchFinite
import Run18SameBranchMatch

/-! For a given size greater than two, ties between the two endpoint shapes occur at only finitely many entropies. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g q : ℝ → ℝ}


theorem samebranch18_result (ha : 1 < α) (hm : 1 < m) :
    {r ∈ Ioi (0:ℝ) | samebranch18D m α r = 0}.Finite := by
  have h₀ : 0 < m := by omega
  obtain ⟨g,hg,hz,he⟩ := samebranch18_match ha h₀
  have hp : AnalyticAt ℝ (fun t => twinray18W m 1 t - twinray18W 1 m (g t)) 0 :=
    (twinray18_result h₀ zero_lt_one 0).sub
      ((twinray18_result zero_lt_one h₀ 0).comp_of_eq hg hz)
  refine samebranch18_finite (samebranch18_open ha h₀) hp ?_ (samebranch18_tail ha hm)
  filter_upwards [he] with x hx hx'
  obtain ⟨hpos,heq⟩ := hx hx'
  rw [samebranch18D,twincompare18Q,← heq,twinlevel18_result zero_lt_one h₀ ha hpos]

theorem samebranch18_levels (ha : 1 < α) (hm : 1 < m) :
    {h ∈ Ioo (log m) (log (((m+1:ℕ):ℝ))) |
      orbit11Track 1 0 m α h (1/2) = orbit11Track m 0 1 α h (1/2)}.Finite := by
  have h₀ : 0 < m := by omega
  refine ((samebranch18_result ha hm).image (twinlevel18H m 1 α)).subset ?_
  rintro h ⟨hh,he⟩
  obtain ⟨r,hr,rfl⟩ := twininverse18_exists h₀ zero_lt_one ha
    (h:=h) (by simpa only [Nat.cast_add] using hh)
  refine ⟨r,⟨mem_Ioi.mpr hr,?_⟩,rfl⟩
  rw [samebranch18D,twincompare18Q,he,twinlevel18_result h₀ zero_lt_one ha hr,sub_self]

end Selection
