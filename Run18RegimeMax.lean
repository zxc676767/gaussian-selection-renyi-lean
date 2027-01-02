import Run18RegimeSplit
import Run18LowEndsMax

/-! A second input-only region giving exactly three maximizing levels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

variable [NeZero n]

theorem regime18_max (hn : 3 ≤ n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (hK : 10 ≤ bandtest18K h) (hg : Regime18Small n a h)
    (ho : Orbit11Opt true a h p) :
    ∃ x y z, Orbit11Levels p 1 1 (n-2) x y z := by
  have hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy a q = h} p := ho.2.2
  obtain ⟨v,hs,hf⟩ := max_solution ha hh.1 (lowends18_entropy hn hh).2 ho.1 ho.2.1 hm
  obtain ⟨i,j,H⟩ := bandtest18_choose hn hs.law ha hs.level hh
  have hc := hs.full10_three ha (hs.full10_window quad10_closed)
  exact ⟨p i,p j,H.three hn hf hc (fun _ => H.unique)
    (fun _ => hs.regime18_split hn ha H hK hg hm)⟩

end Selection
