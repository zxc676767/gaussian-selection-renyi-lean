import Sweep11Closed
import Focus11Box

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem gaussian_triad11_remaining (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p)
    (h3 : 2 < (positiveMasses p).card) :
    α ∈ Ioo sweep11Left sweep11Right ∧
    h ∈ Ioo (binary10Edge α (4/5)) (log 3-0.00000036) ∧
    (positiveSupport p).card = 3 ∧
    ∃ x y, Focus11Box x y ∧
      (α ≤ 1.1 → log (triad11Integral x y (-x) / triad11Integral x y (-(x+y))) < 4.5) ∧
      (21/4 ≤ log (triad11Integral x y (-x) / triad11Integral x y (-(x+y))) →
          h ∈ Ioo (log 2 + 0.00001) (log 2 + 0.017)) ∧
      ∃ a ∈ Icc (0:ℝ) (x+y), ¬Triad11Four (triad11Integral x y) a := by
  obtain ⟨hα,hh,hc⟩ := gaussian_sweep11_local ha hp he hm h3
  have hr := hα.2
  unfold sweep11Right at hr
  have hu : α ≤ 1.25 := by linarith only [hr,triad_interval.2]
  exact ⟨hα,hh,hc.2.2.2.1,gaussian_focus11_box sharp10_matches ha hu hp he hm h3⟩

/-- A sufficient test at positive price gaps. The test itself is an open premise. -/
def Triad11Test : Prop :=
  ∀ x y, Focus11Box x y →
    ∀ a ∈ Icc (0:ℝ) (x+y), Triad11Four (triad11Integral x y) a

theorem gaussian_triad11_of_test (ht : Triad11Test)
    (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) :
    (positiveMasses p).card ≤ 2 := by
  by_contra! h3
  obtain ⟨_,_,_,x,y,hb,_,_,a,ha',hf⟩ := gaussian_triad11_remaining ha hp he hm h3
  exact hf (ht x y hb a ha')

theorem gaussian_triad11_total_of_test (ht : Triad11Test) :
    sweep11Total sweep11Left sweep11Right = 0 := by
  apply gaussian_sweep11_all.mp
  intro α ha n hn p h hp he hm
  letI := hn
  apply gaussian_triad11_of_test ht ha hp he
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

end Selection
