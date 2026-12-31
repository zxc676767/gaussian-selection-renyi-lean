import Orbit11Obstacle

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {α h v : ℝ}

theorem orbit11_three_benchmark (hh : h ∈ Ioo 0 (log 3)) :
    Orbit11Benchmark 3 α h v ↔
      v ≤ orbit11Track 1 0 2 α h (1/2) ∧
      (h < log 2 → v ≤ orbit11Track 1 0 1 α h (1/2)) ∧
      (h = log 2 → v ≤ orbit11UniformWidth 2) ∧
      (log 2 < h → v ≤ orbit11Track 2 0 1 α h (1/2)) := by
  have he : Orbit11Strip false 3 1 0 2 h := by
    norm_num [Orbit11Strip,Orbit11Row,hh.1,hh.2]
  have h₁ : Orbit11Strip false 3 1 0 1 h ↔ h < log 2 := by
    norm_num [Orbit11Strip,Orbit11Row,hh.1]
  have h₂ : Orbit11Strip false 3 2 0 0 h ↔ h = log 2 := by
    norm_num [Orbit11Strip,Orbit11Row]
  have h₃ : Orbit11Strip false 3 2 0 1 h ↔ log 2 < h := by
    norm_num [Orbit11Strip,Orbit11Row,hh.2]
  constructor
  · intro hb
    exact ⟨hb _ _ he,fun h => hb _ _ (h₁.mpr h),fun h => hb _ _ (h₂.mpr h),
      fun h => hb _ _ (h₃.mpr h)⟩
  rintro ⟨hw,hx,hy,hz⟩ k m S
  have hk := S.2.1
  have hn := S.1
  rcases (show (k = 1 ∧ m = 0) ∨ (k = 1 ∧ m = 1) ∨ (k = 1 ∧ m = 2) ∨
      (k = 2 ∧ m = 0) ∨ (k = 2 ∧ m = 1) ∨ (k = 3 ∧ m = 0) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num [Orbit11Strip,hh.1.ne'] at S
  · exact hx (h₁.mp S)
  · exact hw
  · exact hy (h₂.mp S)
  · exact hz (h₃.mp S)
  norm_num [Orbit11Strip,hh.2.ne] at S

def orbit11End3 (α h : ℝ) :=
  min (orbit11Track 1 0 2 α h (1/2))
    (if h < log 2 then orbit11Track 1 0 1 α h (1/2)
      else if h = log 2 then orbit11UniformWidth 2
      else orbit11Track 2 0 1 α h (1/2))

theorem orbit11_three_end (hh : h ∈ Ioo 0 (log 3)) :
    Orbit11Benchmark 3 α h v ↔ v ≤ orbit11End3 α h := by
  rw [orbit11_three_benchmark hh,orbit11End3,le_min_iff]
  rcases lt_trichotomy h (log 2) with ht|ht|ht
  · simp [ht,ht.ne,not_lt.mpr ht.le]
  · simp [ht]
  simp [ht,not_lt.mpr ht.le,ht.ne']

theorem orbit11_three_end_iff (hl : 1.1 ≤ α) (hu : α ≤ 1.25) :
    Orbit11Obstacle α h ↔ h ∈ Ioo 0 (log 3) ∧
      ∃ u ∈ Ioo (0:ℝ) 1, orbit11Track 1 1 1 α h u ≤ orbit11End3 α h := by
  rw [orbit11_obstacle_middle hl hu,Orbit11Competition]
  rw [show ((1+1+1:ℕ):ℝ) = 3 by norm_num]
  constructor
  · rintro ⟨_,hh,u,hv,hb⟩
    exact ⟨hh,u,hv,(orbit11_three_end hh).mp hb⟩
  rintro ⟨hh,u,hv,hb⟩
  exact ⟨by decide,hh,u,hv,(orbit11_three_end hh).mpr hb⟩

end Selection
