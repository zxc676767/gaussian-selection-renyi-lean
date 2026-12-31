import Sweep11Exact
import Orbit11Middle

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {α h : ℝ}

theorem sweep11_end (ha : 1 < α)
    (hr : 1.25 < α → ¬Orbit11Obstacle α h) :
    Orbit11Obstacle α h ↔ h ∈ Ioo 0 (log 3) ∧
      ∃ u ∈ Ioo (0:ℝ) 1, orbit11Track 1 1 1 α h u ≤ orbit11End3 α h := by
  have ht : Orbit11Obstacle α h ↔ Orbit11Competition 1 α h := by
    refine ⟨fun ho => (sweep11_competes ha (le_of_not_gt (fun h => hr h ho))).mp ho,
      fun hc => hc.obstacle ha⟩
  rw [ht,Orbit11Competition,show ((1+1+1:ℕ):ℝ) = 3 by norm_num]
  constructor
  · rintro ⟨_,hh,u,hv,hb⟩
    exact ⟨hh,u,hv,(orbit11_three_end hh).mp hb⟩
  rintro ⟨hh,u,hv,hb⟩
  exact ⟨by decide,hh,u,hv,(orbit11_three_end hh).mpr hb⟩

theorem sweep11_strict (ha : 1 < α) (hr : 1.25 < α → ¬Orbit11Obstacle α h)
    (hh : h ∈ Ioo 0 (log 3)) :
    (¬Orbit11Obstacle α h) ↔ ∀ u ∈ Ioo (0:ℝ) 1,
      orbit11End3 α h < orbit11Track 1 1 1 α h u := by
  rw [sweep11_end ha hr,and_iff_right hh]
  simp only [not_exists,not_and,not_le]

theorem sweep11_small (ha : 1 < α) (hu : α ≤ 1.25) (ho : Orbit11Obstacle α h) :
    binary10Edge α binary10C < h := by
  obtain ⟨n,hn,p,⟨hp,he,hm⟩,h3⟩ := ho
  letI := hn
  by_contra! hlo
  exact h3.not_le (gaussian_inter11_min_two ha hu hp he
    (Or.inr (Or.inr (Or.inl hlo))) hm).1

end Selection
