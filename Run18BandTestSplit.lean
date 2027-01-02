import Run18BandTestTests
import MaxExchange

/-! The two signs exclude a repeated runner-up at opposite extrema. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

variable [NeZero n]

theorem PriceSolution.bandtest18_min (hs : PriceSolution a h p v)
    (hn : 3 ≤ n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (H : BandTest18Pair p a h i j) (hg : BandTest18Large n a h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy a q = h} p)
    (hk : p k = p j) : k = j := by
  by_contra hne
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have hu := (hs.bandtest18_tests hn ha hh hf H).1 hg
  rw [hs.near_ratio_eq hf H.pos] at hu
  apply hu.not_le
  apply hs.repeated_min ha H.pos (Ne.symm hne) hk.symm H.lt _
    (fun l hl => (hf.price l (mem_positiveSupport.mp hl)).2.2)
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

theorem PriceSolution.bandtest18_max (hs : PriceSolution a h p v)
    (hn : 3 ≤ n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (H : BandTest18Pair p a h i j) (hg : BandTest18Small n a h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy a q = h} p)
    (hk : p k = p j) : k = j := by
  by_contra hne
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have hl := (hs.bandtest18_tests hn ha hh hf H).2 hg
  rw [hs.near_ratio_eq hf H.pos] at hl
  apply hl.not_le
  apply gaussian_max_exchange hs ha H.pos hf (Ne.symm hne) hk.symm H.lt
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMaxOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

end Selection
