import Run18RateWindowResult

/-! An entropy strictly below entry r cannot select support larger than r plus two, independently of the table length. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinycut18_cap {r k : ℕ} (hs : StrictMono (ratewindow18H l u))
    (hh : h < rateuniversal18H r u) (hk : k ∈ ratewindow18Set l u h) :
    k ≤ r+2 := by
  let H := ratewindow18H l u
  have he : (Finset.univ.filter (fun i => H i ≤ h)).card ≤ r := by
    rcases lt_or_ge r (l-1) with hr|hr
    · let i : Fin (l-1) := ⟨r,hr⟩
      have hi : h < H i := hh
      have hc : (Finset.univ.filter (fun j => H j < H i)).card = i.val :=
        trrank18_count i.isLt.le fun _ => hs.lt_iff_lt
      refine (Finset.card_le_card ?_).trans_eq hc
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hj).2).trans_lt hi⟩
    · exact (Finset.card_filter_le _ _).trans (by simpa only [Finset.card_univ,Fintype.card_fin] using hr)
  have hf : (Finset.univ.filter (fun i => H i < h)).card ≤ r :=
    (Finset.card_le_card (fun j hj => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,((Finset.mem_filter.mp hj).2).le⟩)).trans he
  change k = 2+(Finset.univ.filter (fun i => H i < h)).card ∨
    k = 2+(Finset.univ.filter (fun i => H i ≤ h)).card at hk
  omega

end Selection
