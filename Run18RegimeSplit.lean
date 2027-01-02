import Run18RegimeSign
import MaxExchange

/-! A repeated second mass cannot maximize under this test. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

variable [NeZero n]

theorem PriceSolution.regime18_split (hs : PriceSolution a h p v)
    (hn : 3 ≤ n) (ha : 1 < a)
    (H : BandTest18Pair p a h i j) (hK : 10 ≤ bandtest18K h) (hg : Regime18Small n a h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy a q = h} p)
    (hk : p k = p j) : k = j := by
  by_contra hne
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have hl := hs.regime18_sign hn ha hf H hK hg
  rw [hs.near_ratio_eq hf H.pos] at hl
  apply hl.not_le
  apply gaussian_max_exchange hs ha H.pos hf (Ne.symm hne) hk.symm H.lt
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMaxOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

end Selection
