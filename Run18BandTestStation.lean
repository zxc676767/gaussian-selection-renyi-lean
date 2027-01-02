import Run18BandTestTests
import Quad10Closed
import Full10Multiplicity

/-! In the large-test region every stationary law has two positive
masses, even before taking a second variation. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

theorem BandTest18Pair.unique (H : BandTest18Pair p a h i j) (he : p k = p i) :
    k = i := by
  by_contra hk
  exact H.lt.not_le (he.symm.trans_le (H.rest k hk))

theorem PriceSolution.bandtest18_station (hs : PriceSolution a h p v)
    (hn : 3 ≤ n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (H : BandTest18Pair p a h i j) (hg : BandTest18Large n a h)
    (hk : k ≠ i) (hp : 0 < p k) : p k = p j := by
  apply (H.rest k hk).eq_of_not_lt
  intro he
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have hu := (hs.bandtest18_tests hn ha hh hf H).1 hg
  have ht := H.lt.trans_le (hf.stationary i (H.pos.trans H.lt)).2.1
  have hl := (hs.full10_pair ha (hs.full10_window quad10_closed) hf hp he ht).2.1
  exact hl.not_le hu.le

end Selection
