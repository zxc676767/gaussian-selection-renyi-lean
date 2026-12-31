import Orbit11Ray

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory ProbabilityTheory
variable {k l m : ℕ} {u d : ℝ}

/-- Admissibility of a three-block direction. The middle multiplicity
may vanish, giving exactly the two-level ray. -/
structure Orbit11Shape (k l m : ℕ) (u : ℝ) : Prop where
  left : 0 < k
  right : 0 < m
  middle : 0 < u
  bound : u < 1

namespace Orbit11Shape
variable (h : Orbit11Shape k l m u)
include h

theorem score_pos (d w : ℝ) : 0 < orbit11J k l m u d w := by
  let B := Orbit11Block.canon (le_refl (k+l+m))
  obtain ⟨hp,he⟩ := B.seed_ok h.left
  rw [← B.score he]
  exact gaussianJ_pos hp _ _

theorem score_strict (d : ℝ) : StrictMono (orbit11J k l m u d) := by
  let B := Orbit11Block.canon (le_refl (k+l+m))
  obtain ⟨hp,he⟩ := B.seed_ok h.left
  rw [← B.score he]
  exact gaussianJ_strictMono hp _

theorem ordered (hd : 0 < d) :
    0 < orbit11C k l m u d ∧ orbit11C k l m u d < orbit11B k l m u d ∧
    orbit11B k l m u d < orbit11A k l m u d := by
  refine ⟨h.score_pos _ _,h.score_strict d ?_,h.score_strict d ?_⟩
  · exact neg_lt_neg (mul_lt_of_lt_one_left hd h.bound)
  exact neg_lt_zero.mpr (mul_pos h.middle hd)

theorem total (d : ℝ) :
    k * orbit11A k l m u d + l * orbit11B k l m u d + m * orbit11C k l m u d = 1 := by
  letI : NeZero (k+l+m) := ⟨by have := h.left; omega⟩
  let B := Orbit11Block.canon (le_refl (k+l+m))
  exact (B.vector_law (h.score_pos d _) (h.score_pos d _) (h.score_pos d _)).mp
    (B.ray_law h.left u d)

theorem zero :
    orbit11A k l m u 0 = 1/(k+l+m:ℝ) ∧
    orbit11B k l m u 0 = 1/(k+l+m:ℝ) ∧
    orbit11C k l m u 0 = 1/(k+l+m:ℝ) := by
  have hs := h.total 0
  have hk := h.left
  have ht : 0 < (k+l+m:ℝ) := by positivity
  simp only [orbit11A,orbit11B,orbit11C,mul_zero,neg_zero] at hs ⊢
  rw [← add_mul,← add_mul] at hs
  have hh := (eq_div_iff ht.ne').mpr ((mul_comm _ _).trans hs)
  exact ⟨hh,hh,hh⟩

theorem kernel_int (d w : ℝ) :
    Integrable (fun t => orbit11D k l m u d t * gaussianOmega (t-w)) := by
  let B := Orbit11Block.canon (le_refl (k+l+m))
  obtain ⟨hp,he⟩ := B.seed_ok h.left
  simp only [← B.kernel he]
  exact gaussianJ_kernel_integrable hp _ _

theorem sorted (hd : 0 ≤ d) :
    orbit11C k l m u d ≤ orbit11B k l m u d ∧ orbit11B k l m u d ≤ orbit11A k l m u d := by
  rcases hd.eq_or_lt with hd|hd
  · subst d
    rw [h.zero.1,h.zero.2.1,h.zero.2.2]
    exact ⟨le_rfl,le_rfl⟩
  exact ⟨(h.ordered hd).2.1.le,(h.ordered hd).2.2.le⟩

end Orbit11Shape

end Selection
