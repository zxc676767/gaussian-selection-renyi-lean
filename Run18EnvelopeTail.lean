import Run18EnvelopeTie

/-! A maximum over infinitely many adjacent cuts is attained in a
finite, data-dependent search interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def envelope18Set (d : ℕ) : Set ℝ :=
  {x | ∃ j ≥ d, x = envelope18Peak j}

def envelope18Tail (d : ℕ) := sSup (envelope18Set d)

def envelope18Stop (d : ℕ) := atlas18K (envelope18Peak d)

variable {d j : ℕ} {b : ℝ}

theorem envelope18_bound (hb : 0 < b) (hj : 2 ≤ j)
    (hh : b ≤ envelope18Peak j) : j < atlas18Base b :=
  (atlas18_greatest hb).2 ((envelope18_iff hb hj).mpr hh)

theorem envelope18_range (hd : 2 ≤ d) (hj : d ≤ j)
    (hh : envelope18Peak d ≤ envelope18Peak j) :
    j < envelope18Stop d := by
  have hp := envelope18_positive hd
  obtain ⟨_,hi,hu⟩ := atlas18_bounds hp
  exact (envelope18_bound hp (hd.trans hj) hh).trans_le (hi.trans hu)

theorem envelope18_max (hd : 2 ≤ d) :
    ∃ k ∈ Finset.Ico d (envelope18Stop d), envelope18Tail d = envelope18Peak k ∧
      ∀ j ≥ d, envelope18Peak j ≤ envelope18Tail d := by
  let S := Finset.Ico d (envelope18Stop d)
  have hm : d ∈ S := Finset.mem_Ico.mpr ⟨le_rfl,envelope18_range hd le_rfl le_rfl⟩
  obtain ⟨k,hk,ht⟩ := S.exists_max_image envelope18Peak ⟨d,hm⟩
  have hu (j : ℕ) (hj : d ≤ j) : envelope18Peak j ≤ envelope18Peak k := by
    rcases le_total (envelope18Peak j) (envelope18Peak d) with he|he
    · exact he.trans (ht d hm)
    exact ht j (Finset.mem_Ico.mpr ⟨hj,envelope18_range hd hj he⟩)
  have hg : IsGreatest (envelope18Set d) (envelope18Peak k) := by
    refine ⟨⟨k,(Finset.mem_Ico.mp hk).1,rfl⟩,?_⟩
    rintro x ⟨i,hi,rfl⟩
    exact hu i hi
  exact ⟨k,hk,hg.csSup_eq,fun j hj => (hu j hj).trans_eq hg.csSup_eq.symm⟩

end Selection
