import Slide11Secant
import Full10Main

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap
variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.bound11_two_high (hp : PriceSolution α h p v)
    (hs : Slide11Span (-30000000) 30000000) (h3 : RankThree triadOrder) (ht : triadOrder ≤ α) :
    (positiveMasses p).card ≤ 2 := by
  have ha : 1 < α := by linarith only [ht,triad_interval.1]
  apply hp.two_of_compact_test (by linarith only [ht,triad_interval.1])
  intro _ i j k hk hkj hji hb
  have hj := hk.trans hkj
  have hki := hkj.trans hji
  exact slide11_rank_secant hp.law (by linarith only [ht,triad_interval.1]) hs
    (hj.trans hji) hj hk (fun h => hji.ne (congrArg p h.symm))
    (fun h => hki.ne (congrArg p h.symm)) (fun h => hkj.ne (congrArg p h.symm))
    (hp.ordered ha hj hji).le (hp.ordered ha hk hkj).le (hp.ordered ha hk hki)
    (fun l h => (hb l h).1) (fun _ => ⟨triadOrder,by linarith only [triad_interval.1],ht,h3⟩)

theorem bound11_face_high [NeZero n] (hs : Slide11Span (-30000000) 30000000)
    (h3 : RankThree triadOrder) (ht : triadOrder ≤ α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p ∨
      IsLocalMaxOn gaussianWidth (full10Face α h p) p) :
    (positiveMasses p).card ≤ 2 := by
  have ha : 1 < α := by linarith only [ht,triad_interval.1]
  obtain ⟨_,hv⟩ := full10_face_solution ha hp he (full10_local_stationary ha hp hm)
  exact hv.bound11_two_high hs h3 ht

end Selection
