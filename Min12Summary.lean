import Min12Tests
import Inter11Fourteen
import Bound11Closed

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

open SharpGap

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

/-- A local three-level minimum in any dimension must simultaneously fail
the rational test and the two-endpoint curvature test at one pair of gaps. -/
theorem gaussian_min12_remaining (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p)
    (h3 : 2 < (positiveMasses p).card) :
    α ∈ Ioo (1+1/14) triadOrder ∧ (positiveSupport p).card = 3 ∧
      ∃ x y, Min12Region x y ∧
        (α ≤ 1.1 → log (min12B x y/min12C x y) < 4.5) ∧
        (21/4 ≤ log (min12B x y/min12C x y) →
          h ∈ Ioo (log 2+0.00001) (log 2+0.017)) ∧
        Min12Necessary (min12A x y) (min12B x y) (min12C x y) x y (α-1) ∧
        ¬Min12Pass x y ∧ ¬Min12Check x y ∧ 0 ≤ Min12Trial x y (α-1) ∧ ¬Min12EndTest x y := by
  have ht : α < triadOrder := lt_of_not_ge fun ht =>
    h3.not_le (gaussian_bound11_faces ht hp he (Or.inl hm))
  have hu : α ≤ 1.25 := by linarith only [ht,triad_interval.2]
  have hl : 1+1/14 < α := by
    obtain ⟨_,hs⟩ := curve10_face_solution ha hp he hm
    by_contra! h
    exact h3.not_le (hs.inter11_fourteen ha (by linarith only [h]) hm)
  obtain ⟨hn,x,y,hr,h1,h2,hh,hp'⟩ := gaussian_min12_region ha hu hp he hm h3
  have hβ : α-1 ∈ Icc (1/14:ℝ) (1/4) := ⟨by linarith only [hl],by linarith only [hu]⟩
  exact ⟨⟨hl,ht⟩,hn,x,y,hr,h1,h2,hh,hp',min12_restrictions hr hβ hh⟩

theorem gaussian_min12_reduce
    (hb : ∀ x y, Min12Region x y → Min12Pass x y ∨ Min12Check x y ∨ Min12EndTest x y)
    (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) :
    (positiveMasses p).card ≤ 2 := by
  by_contra! h3
  obtain ⟨_,_,x,y,hr,_,_,_,h1,h2,_,h3'⟩ := gaussian_min12_remaining ha hp he hm h3
  exact h3' (((hb x y hr).resolve_left h1).resolve_left h2)

theorem gaussian_min12_test
    (hb : ∀ x y, Min12Region x y → ∀ t ∈ Ioo (1/14:ℝ) (1/4), Min12Trial x y t < 0)
    (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) :
    (positiveMasses p).card ≤ 2 := by
  by_contra! h3
  obtain ⟨ht,_,x,y,hr,_,_,_,_,_,h1,_⟩ := gaussian_min12_remaining ha hp he hm h3
  exact h1.not_lt (hb x y hr (α-1)
    ⟨by linarith only [ht.1],by linarith only [ht.2,triad_interval.2]⟩)

end Selection
