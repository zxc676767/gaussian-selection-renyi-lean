import Run18DropSet

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {b ε : ℝ} {n : ℕ} [NeZero n]

theorem drop18_pos {x : ℝ} (hx : x ∈ drop18Set n b) : 0 < x := by
  obtain ⟨_,_,_,_,_,_,_,hp,hq,rfl⟩ := hx
  exact (drop18_ratio hp.1 hq.1 b).1

theorem Drop18Window.comparison (s : Drop18Window b ε) {x : ℝ}
    (hx : x ∈ drop18Set n b) :
    2*b*log x < drop18L (floor18U n b) + 2*ε := by
  obtain ⟨a,c,p,q,ha,hc,_,hp,hq,rfl⟩ := hx
  exact drop18_upper s.pos ha hc hp.1 hq.1 (s.fits n a p ha hp) (s.fits n c q (ha.trans hc) hq)

theorem Drop18Window.sample (s : Drop18Window b ε) (hn : 1 < n) :
    ∃ p q : Fin n → ℝ, Orbit11Opt false (1+b) (rare18H b) p ∧
      Orbit11Opt false (1+b) drop18H q ∧ drop18Ratio p q ∈ drop18Set n b :=
  drop18_realized s.pos s.early s.late (drop18_mid.2.le.trans (drop18_log hn))

theorem Drop18Window.bound (s : Drop18Window b ε) (hn : 1 < n) :
    |2*b*log (drop18D n b)-drop18L (floor18U n b)| < 3*ε := by
  obtain ⟨p,q,hp,hq,hr⟩ := s.sample hn
  have hm := drop18_max s.pos hn
  have hl := s.lower hp hq
  have ht := mul_le_mul_of_nonneg_left (log_le_log (drop18_pos hr) (hm.2 hr))
    (by linarith only [s.pos] : 0 ≤ 2*b)
  exact abs_lt.mpr ⟨by linarith only [hl,ht],by linarith only [s.comparison hm.1,s.err]⟩

end Selection
