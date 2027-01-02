import Run18LowEndsTwo
import Run18LowEndsThree
import Run18BandTestJoint
import Run18PeakLaw

/-! The two possible maximizing shapes in the elementary regions. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

theorem lowends18_entropy (hn : 3 ≤ n) (hh : h ∈ Ioo 0 (log 2)) :
    h ∈ Ioo 0 (log n) :=
  ⟨hh.1,hh.2.trans (log_lt_log (by norm_num)
    (by exact_mod_cast (show 2 < n from hn)))⟩

variable [NeZero n]

theorem lowends18_max (hn : 3 ≤ n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (ho : Orbit11Opt true a h p) :
    (BandTest18Large n a h → TwoPattern p 1 (n-1)) ∧
    (BandTest18Small n a h → ∃ x y z, Orbit11Levels p 1 1 (n-2) x y z) := by
  have hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy a q = h} p := ho.2.2
  obtain ⟨v,hs,hf⟩ := max_solution ha hh.1 (lowends18_entropy hn hh).2 ho.1 ho.2.1 hm
  obtain ⟨i,j,H,hi,hg,hl⟩ := hs.bandtest18_joint hn ha hh
  refine ⟨fun hq => H.two_max hf hi (hg hq).1,?_⟩
  intro ht
  have hc := hs.full10_three ha (hs.full10_window quad10_closed)
  exact ⟨p i,p j,H.three hn hf hc hi (hl ht hm)⟩

theorem lowends18_min (hn : 3 ≤ n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (hg : BandTest18Large n a h) (ho : Orbit11Opt false a h p) : TwoPattern p 1 1 := by
  have hm : IsMinOn gaussianWidth {q | Law q ∧ entropy a q = h} p := ho.2.2
  obtain ⟨v,hs⟩ := min_solution ha ho.1 ho.2.1 hm
  obtain ⟨i,j,H,hi,hl,_⟩ := hs.bandtest18_joint hn ha hh
  exact H.two_min ho.1 hi ((hl hg).2 hm) (hl hg).1

end Selection
